module

public import Lynx
public import HexSolverLaws.Unions

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.intersect/2` on constraints of any type.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

theorem to_range_fun (n : Nat) (x : Term) :
    (DT n).pure (.function false "Elixir.HexSolver.Constraint" "to_range" 1 #[]) #[x] =
      Elixir.HexSolver.Constraint.«to_range/1» x := by
  cases n <;> rfl

theorem normalize_fun (n : Nat) (x : Term) :
    (DT n).pure (.function true "Elixir.HexSolver.Constraints.Range" "normalize" 1 #[]) #[x] =
      Elixir.HexSolver.Constraints.Range.«normalize/1» x := by
  cases n <;> rfl

/-- `Enum.map/2` with a function value of arity 1 that computes `F` on terms. -/
theorem map_list {α β : Type} (D : Dispatcher) (f : Term) (ta : α → Term) (tb : β → Term) (F : α → β)
    (l : List α) (hf : Erlang.erlang.«is_function/2» f (.integer 1) = .ok Term.true)
    (h : ∀ x ∈ l, D.pure f #[ta x] = .ok (tb (F x))) :
    Elixir.Enum.«map/2» D (Term.list (l.map ta)) f = .ok (Term.list ((l.map F).map tb)) := by
  have inner : Elixir.Enum.«-map/2-lists^map/1-/2» D (Term.list (l.map ta)) f =
      .ok (Term.list ((l.map F).map tb)) := by
    induction l with
    | nil =>
      rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
      simp [hf]
    | cons x xs ih =>
      rw [Elixir.Enum.«-map/2-lists^map/1-/2».eq_def]
      simp [h x List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem _ hy))]
  simp [Elixir.Enum.«map/2», is_list_list, inner]

theorem reverse2_list (l m : List Term) :
    Erlang.lists.«reverse/2» (Term.list l) (Term.list m) = .ok (Term.list (l.reverse ++ m)) := by
  induction l generalizing m with
  | nil => rfl
  | cons x xs ih =>
    show Erlang.lists.«reverse/2» (.cons x (Term.list xs)) (Term.list m) = _
    rw [Erlang.lists.«reverse/2», show Term.cons x (Term.list m) = Term.list (x :: m) from rfl, ih,
      List.reverse_cons, List.append_assoc]
    rfl

theorem reverse_list (D : Dispatcher) (l : List Term) :
    Elixir.Enum.«reverse/1» D (Term.list l) = .ok (Term.list l.reverse) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest =>
    have := reverse2_list (c :: rest) [b, a]
    show Elixir.Enum.«reverse/1» D (.cons a (.cons b (Term.list (c :: rest)))) = _
    rw [Elixir.Enum.«reverse/1», this]
    · simp
    · intro h; cases h

theorem is_function_to_range :
    Erlang.erlang.«is_function/2» (.function false "Elixir.HexSolver.Constraint" "to_range" 1 #[]) (.integer 1) =
      .ok Term.true := by
  rfl

/-! ### The clauses of `intersect/2` -/

open Elixir.HexSolver in
theorem intersect_union_code (D D' : Dispatcher) (hD : D.inner = some D') (ps : List CM) (t : Term) :
    Constraint.«intersect/2» D (unionL ps) t =
      (do
        let a ← Constraint.«to_ranges/1» D' (unionL ps)
        let b ← Constraint.«to_ranges/1» D' t
        Constraint.«do_intersect/3» D' a b .nil) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«intersect/2».eq_def]
  hs_maps
  simp

open Elixir.HexSolver in
theorem intersect_empty_code (D D' : Dispatcher) (hD : D.inner = some D') (t : Term) :
    Constraint.«intersect/2» D CM.empty.term t = .ok CM.empty.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«intersect/2».eq_def]
  hs_maps

open Elixir.HexSolver in
theorem intersect_ver_code (D D' : Dispatcher) (hD : D.inner = some D') (x : VS) (t : Term) (b : Bool)
    (h : Constraint.«allows?/2» D' t x.term = .ok (boolT b)) :
    Constraint.«intersect/2» D x.term t = .ok (if b then x.term else CM.empty.term) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«intersect/2».eq_def]
  hs_maps
  cases b <;> simp [h]

open Elixir.HexSolver in
theorem intersect_range_empty_code (D D' : Dispatcher) (hD : D.inner = some D') (l : RM) :
    Constraint.«intersect/2» D l.term CM.empty.term = .ok CM.empty.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«intersect/2».eq_def]
  hs_maps
  simp

open Elixir.HexSolver in
theorem intersect_range_ver_code (D D' : Dispatcher) (hD : D.inner = some D') (l : RM) (x : VS) :
    Constraint.«intersect/2» D l.term x.term = .ok (if allowsR l x then x.term else CM.empty.term) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«intersect/2».eq_def]
  hs_maps
  cases h : allowsR l x <;> simp [allows_code, h]

open Elixir.HexSolver in
theorem intersect_range_union_code (D D' : Dispatcher) (hD : D.inner = some D') (l : RM) (ps : List CM) :
    Constraint.«intersect/2» D l.term (unionL ps) = Constraint.«intersect/2» D' (unionL ps) l.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«intersect/2».eq_def]
  hs_maps
  simp

/-! ### Ordered lists of ranges -/

/-- Some range of the list allows the version. -/
def allowsL (rs : List RM) (v : VS) : Bool := rs.any (allowsR · v)

/-- Each range is strictly lower than the next. -/
def SortedR : List RM → Prop
  | r :: s :: rest => slower r s = true ∧ SortedR (s :: rest)
  | _ => True

theorem below_high (s : RM) (v : VS) (sv : validR s = true) (h : lowOK s.lo s.il v = false) :
    highOK s.hi s.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := s
  hs_keys (okeys lo ++ okeys hi ++ [v.key])
  revert sv h
  cases lo <;> cases hi <;> cases il <;> cases ih <;>
    (try simp only [validR, lowOK, highOK]) <;> hs_rank <;> intro sv h <;> hs_omega

/-- A version below the maximum of the first range of an ordered list is in no
other range of it. -/
theorem chain_below : ∀ (r : RM) (rest : List RM), SortedR (r :: rest) → (∀ s ∈ rest, validR s = true) →
    ∀ v, highOK r.hi r.ih v = true → allowsL rest v = false
  | _, [], _, _, _, _ => rfl
  | r, s :: rest, ⟨hs, sorted⟩, valid, v, h => by
    have low : lowOK s.lo s.il v = false := by
      have := disjoint r s v hs
      simpa [h] using this
    have high := below_high s v (valid s List.mem_cons_self) low
    have tail := chain_below s rest sorted (fun x hx => valid x (List.mem_cons_of_mem _ hx)) v high
    simp only [allowsL, List.any_cons] at tail ⊢
    rw [tail]
    simp [allowsR, low]

theorem ahigher_true (x y : RM) (v : VS) (h : ahigher x y = true) (hy : highOK y.hi y.ih v = true) :
    highOK x.hi x.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := x
  obtain ⟨lo', hi', il', ih'⟩ := y
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  revert h hy
  cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro h hy <;> hs_omega

theorem ahigher_false (x y : RM) (v : VS) (h : ahigher x y = false) (hx : highOK x.hi x.ih v = true) :
    highOK y.hi y.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := x
  obtain ⟨lo', hi', il', ih'⟩ := y
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  revert h hx
  cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro h hx <;> hs_omega

/-! ### `from_list/1` -/

/-- The constraints `from_list/1` normalizes: versions, canonical ranges and the
range of any version, with valid pre-release identifiers. -/
def AccOK : CM → Prop
  | .ver w => PreOK w.2.2.2
  | .range r => canonR r = true ∧ bok r.lo ∧ bok r.hi
  | .any => True
  | .empty => False

def normC : CM → CM
  | .range r => normR r
  | c => c

/-- The model of `from_list/1`. -/
def fromL : List CM → GM
  | [] => .one .empty
  | [c] => .one (normC c)
  | cs => .union (cs.map normC)

open Elixir.HexSolver.Constraints in
theorem normalize_c_code (c : CM) (h : AccOK c) : Range.«normalize/1» c.term = .ok (normC c).term := by
  cases c with
  | ver w => simp [Range.«normalize/1», normC, Term.getMapKeys]
  | range r => exact normalize_code r h.1 h.2.1 h.2.2
  | any => simp [Range.«normalize/1», normC, Term.getMapKeys]
  | empty => exact h.elim

theorem is_function_normalize :
    Erlang.erlang.«is_function/2» (.function true "Elixir.HexSolver.Constraints.Range" "normalize" 1 #[])
      (.integer 1) = .ok Term.true := by
  rfl

open Elixir.HexSolver in
theorem from_list_code (n : Nat) (cs : List CM) (h : ∀ c ∈ cs, AccOK c) :
    Constraint.«from_list/1» (DT n) (Term.list (cs.map CM.term)) = .ok (fromL cs).term := by
  match cs with
  | [] => rfl
  | [c] =>
    simp only [List.map_cons, List.map_nil, Constraint.«from_list/1»]
    exact normalize_c_code c (h c List.mem_cons_self)
  | a :: b :: rest =>
    have m := map_list (DT n) _ CM.term CM.term normC (a :: b :: rest) is_function_normalize (by
      intro c hc
      rw [normalize_fun, normalize_c_code c (h c hc)])
    simp only [List.map_cons] at m ⊢
    simp only [Constraint.«from_list/1», m, fromL]
    rfl

theorem allows_normR (r : RM) (v : VS) : allowsC (normR r) v = allowsR r v := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases lo <;> cases hi <;> simp only [normR] <;> try rfl
  rename_i a b
  split
  · rename_i hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨rfl, rfl⟩, e⟩ := hc
    simp only [allowsC, allowsR]
    hs_keys [a.key, b.key, v.key]
    revert e
    simp only [lowOK, highOK]
    hs_rank
    intro e
    hs_omega
  · rfl

theorem allows_normC (c : CM) (v : VS) : allowsC (normC c) v = allowsC c v := by
  cases c with
  | range r => exact allows_normR r v
  | _ => rfl

theorem anyC_map_normC (cs : List CM) (v : VS) : anyC (cs.map normC) v = anyC cs v := by
  simp only [anyC, List.any_map]
  congr 1
  funext c
  exact allows_normC c v

theorem allows_fromL (cs : List CM) (v : VS) : allowsG (fromL cs) v = anyC cs v := by
  match cs with
  | [] => rfl
  | [c] => simp [fromL, allowsG, anyC, allows_normC]
  | a :: b :: rest => exact anyC_map_normC (a :: b :: rest) v

/-! ### `do_intersect/3` -/

/-- The accumulator of `do_intersect/3` after an intersection. -/
def pushC (c : CM) (acc : List CM) : List CM :=
  match c with
  | .empty => acc
  | c => c :: acc

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem do_intersect_step (D D' D'' : Dispatcher) (hD : D.inner = some D') (hD' : D'.inner = some D'')
    (l r : RM) (c : CM) (hc : intersectR l r = some c) (L R : List RM) (acc : List CM) :
    Constraint.«do_intersect/3» D (Term.list ((l :: L).map RM.term)) (Term.list ((r :: R).map RM.term))
        (Term.list (acc.map CM.term)) =
      if ahigher r l then
        Constraint.«do_intersect/3» D' (Term.list (L.map RM.term)) (Term.list ((r :: R).map RM.term))
          (Term.list ((pushC c acc).map CM.term))
      else
        Constraint.«do_intersect/3» D' (Term.list ((l :: L).map RM.term)) (Term.list (R.map RM.term))
          (Term.list ((pushC c acc).map CM.term)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«do_intersect/3».eq_def]
  simp only [List.map_cons]
  simp only [intersect_code D' D'' hD' l r c hc, ahigher_code]
  cases c <;> cases ahigher r l <;> simp [pushC, Term.getMapKeys]

open Elixir.HexSolver in
theorem do_intersect_done (D D' : Dispatcher) (hD : D.inner = some D') (L R : List RM) (acc : List CM)
    (h : L = [] ∨ R = []) (ok : ∀ c ∈ acc, AccOK c) (n : Nat) (hn : D' = DT n) :
    Constraint.«do_intersect/3» D (Term.list (L.map RM.term)) (Term.list (R.map RM.term))
        (Term.list (acc.map CM.term)) = .ok (fromL acc.reverse).term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD hn
  have fl := from_list_code n acc.reverse (fun c hc => ok c (List.mem_reverse.mp hc))
  rw [List.map_reverse] at fl
  rw [Constraint.«do_intersect/3».eq_def]
  rcases h with rfl | rfl
  · cases R <;> simp [reverse_list, fl]
  · cases L <;> simp [reverse_list, fl]

/-- A bound of a canonical range: present, or exclusive. -/
def canonB (o : Option VS) (i : Bool) : Bool := o.isSome || !i

theorem canonR_iff (r : RM) : canonR r = (canonB r.lo r.il && canonB r.hi r.ih) := rfl

theorem intersect_acc (l r : RM) (c : CM) (hc : intersectR l r = some c) (gl : goodR l) (gr : goodR r) :
    c = .empty ∨ AccOK c := by
  obtain ⟨-, lc, llo, lhi⟩ := gl
  obtain ⟨-, rc, rlo, rhi⟩ := gr
  rw [canonR_iff, Bool.and_eq_true] at lc rc
  have lo : bok (if alower l r then r.lo else l.lo) ∧
      canonB (if alower l r then r.lo else l.lo) (if alower l r then r.il else l.il) = true := by
    split
    · exact ⟨rlo, rc.1⟩
    · exact ⟨llo, lc.1⟩
  have hi : bok (if ahigher l r then r.hi else l.hi) ∧
      canonB (if ahigher l r then r.hi else l.hi) (if ahigher l r then r.ih else l.ih) = true := by
    split
    · exact ⟨rhi, rc.2⟩
    · exact ⟨lhi, lc.2⟩
  unfold intersectR at hc
  split at hc
  · left; simp at hc; exact hc.symm
  · right
    revert lo hi hc
    generalize (if alower l r then r.lo else l.lo) = mn
    generalize (if alower l r then r.il else l.il) = imn
    generalize (if ahigher l r then r.hi else l.hi) = mx
    generalize (if ahigher l r then r.ih else l.ih) = imx
    intro lo hi hc
    cases mn <;> cases mx <;> simp only at hc
    · cases hc; trivial
    · cases hc; exact ⟨by simpa [canonR_iff] using And.intro lo.2 hi.2, lo.1, hi.1⟩
    · cases hc; exact ⟨by simpa [canonR_iff] using And.intro lo.2 hi.2, lo.1, hi.1⟩
    · split at hc
      · split at hc
        · cases hc; exact lo.1
        · cases hc
      · cases hc
        exact ⟨by simpa [canonR_iff] using And.intro lo.2 hi.2, lo.1, hi.1⟩

theorem pushC_ok (l r : RM) (c : CM) (hc : intersectR l r = some c) (gl : goodR l) (gr : goodR r)
    (acc : List CM) (ok : ∀ x ∈ acc, AccOK x) : ∀ x ∈ pushC c acc, AccOK x := by
  rcases intersect_acc l r c hc gl gr with rfl | hok
  · exact ok
  · intro x hx
    cases c <;> simp only [pushC, List.mem_cons] at hx
    all_goals first | exact ok x hx | (rcases hx with rfl | hx <;> first | exact hok | exact ok _ hx)

theorem anyC_pushC (c : CM) (acc : List CM) (v : VS) : anyC (pushC c acc) v = (allowsC c v || anyC acc v) := by
  cases c <;> simp [pushC, anyC, allowsC]

theorem sorted_tail {r : RM} {rest : List RM} (h : SortedR (r :: rest)) : SortedR rest := by
  cases rest with
  | nil => trivial
  | cons => exact h.2

theorem allowsL_cons (r : RM) (rest : List RM) (v : VS) : allowsL (r :: rest) v = (allowsR r v || allowsL rest v) := by
  simp [allowsL]

theorem anyC_reverse (cs : List CM) (v : VS) : anyC cs.reverse v = anyC cs v := by
  simp [anyC, List.any_reverse]

/-- `do_intersect/3` intersects two ordered lists of ranges, taking one level of
call depth for each range it passes. -/
theorem do_intersect_spec : ∀ (k : Nat) (L R : List RM) (acc : List CM), L.length + R.length ≤ k →
    (∀ r ∈ L, goodR r) → SortedR L → (∀ r ∈ R, goodR r) → SortedR R → (∀ c ∈ acc, AccOK c) →
    ∀ n, ∃ g : GM, Elixir.HexSolver.Constraint.«do_intersect/3» (DT (n + k + 1)) (Term.list (L.map RM.term))
        (Term.list (R.map RM.term)) (Term.list (acc.map CM.term)) = .ok g.term ∧
      ∀ v, allowsG g v = (anyC acc v || (allowsL L v && allowsL R v))
  | k, [], R, acc, _, _, _, _, _, ok, n =>
    ⟨fromL acc.reverse, do_intersect_done _ _ (ofTable_inner _ _) [] R acc (.inl rfl) ok _ rfl,
      fun v => by simp [allows_fromL, anyC_reverse, allowsL]⟩
  | k, l :: L, [], acc, _, _, _, _, _, ok, n =>
    ⟨fromL acc.reverse, do_intersect_done _ _ (ofTable_inner _ _) (l :: L) [] acc (.inr rfl) ok _ rfl,
      fun v => by simp [allows_fromL, anyC_reverse, allowsL]⟩
  | 0, l :: L, r :: R, _, hk, _, _, _, _, _, _ => by simp at hk
  | k + 1, l :: L, r :: R, acc, hk, gL, sL, gR, sR, ok, n => by
    have gl := gL l List.mem_cons_self
    have gr := gR r List.mem_cons_self
    obtain ⟨c, hc, -⟩ := intersect_model l r (0, 0, 0, .nil) gl.1 gr.1
    have model : ∀ v, allowsC c v = (allowsR l v && allowsR r v) := by
      intro v
      obtain ⟨c', hc', m⟩ := intersect_model l r v gl.1 gr.1
      rw [hc] at hc'
      cases hc'
      exact m
    have ok' := pushC_ok l r c hc gl gr acc ok
    have step := do_intersect_step (DT (n + (k + 1) + 1)) (DT (n + k + 1)) (DT (n + k))
      (ofTable_inner _ _) (ofTable_inner _ _) l r c hc L R acc
    rw [step]
    simp only [List.length_cons] at hk
    cases ah : ahigher r l
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨g, hg, ag⟩ := do_intersect_spec k (l :: L) R (pushC c acc) (by simp; omega) gL sL
        (fun x hx => gR x (List.mem_cons_of_mem _ hx)) (sorted_tail sR) ok' n
      refine ⟨g, hg, fun v => ?_⟩
      have gap : (allowsR r v && allowsL L v) = false := by
        cases hr : allowsR r v
        · rfl
        · have high : highOK r.hi r.ih v = true := by simp [allowsR] at hr; exact hr.2
          have := chain_below l L sL (fun x hx => (gL x (List.mem_cons_of_mem _ hx)).1) v
            (ahigher_false r l v ah high)
          simp [this]
      rw [ag, anyC_pushC, model, allowsL_cons, allowsL_cons]
      revert gap
      cases allowsR l v <;> cases allowsR r v <;> cases allowsL L v <;> cases allowsL R v <;>
        cases anyC acc v <;> simp
    · simp only [ite_true]
      obtain ⟨g, hg, ag⟩ := do_intersect_spec k L (r :: R) (pushC c acc) (by simp; omega)
        (fun x hx => gL x (List.mem_cons_of_mem _ hx)) (sorted_tail sL) gR sR ok' n
      refine ⟨g, hg, fun v => ?_⟩
      have gap : (allowsR l v && allowsL R v) = false := by
        cases hl : allowsR l v
        · rfl
        · have high : highOK l.hi l.ih v = true := by simp [allowsR] at hl; exact hl.2
          have := chain_below r R sR (fun x hx => (gR x (List.mem_cons_of_mem _ hx)).1) v
            (ahigher_true r l v ah high)
          simp [this]
      rw [ag, anyC_pushC, model, allowsL_cons, allowsL_cons]
      revert gap
      cases allowsR l v <;> cases allowsR r v <;> cases allowsL L v <;> cases allowsL R v <;>
        cases anyC acc v <;> simp

/-! ### `to_ranges/1` -/

/-- The ranges `to_ranges/1` makes of a constraint. -/
def toRs : GM → List RM
  | .one .empty => []
  | .one (.ver v) => [pointR v]
  | .one (.range r) => [r]
  | .one .any => [RM.unbounded]
  | .union ps => ps.map toR

open Elixir.HexSolver in
theorem to_ranges_code (n : Nat) (g : GM) (hg : ValidG g) :
    Constraint.«to_ranges/1» (DT n) g.term = .ok (Term.list ((toRs g).map RM.term)) := by
  match g, hg with
  | .one .empty, _ => simp [Constraint.«to_ranges/1», Term.getMapKeys, toRs]
  | .one (.ver v), hv => simp [Constraint.«to_ranges/1», Term.getMapKeys, toRs, to_range_code (.ver v) hv, toR]
  | .one (.range r), _ => simp [Constraint.«to_ranges/1», Term.getMapKeys, toRs]
  | .union ps, ⟨_, oks, _⟩ =>
    have m := map_list (DT n) _ CM.term RM.term toR ps is_function_to_range (by
      intro c hc
      rw [to_range_fun, to_range_code c (oks c hc)])
    simp [Constraint.«to_ranges/1», Term.getMapKeys, toRs, m]

theorem vc_refl (a : VS) : vc a a = .eq := by
  simp [vc, tcmp]

theorem good_point (v : VS) (h : PreOK v.2.2.2) : goodR (pointR v) :=
  ⟨by simp [validR, pointR, vc_refl], rfl, h, h⟩

theorem allows_point (w v : VS) : allowsR (pointR w) v = (vc w v == .eq) := by
  simp only [pointR, allowsR]
  exact single w w v (vc_refl w)

theorem allows_toR (c : CM) (h : PieceOK c) (v : VS) : allowsR (toR c) v = allowsC c v := by
  cases c with
  | ver w => exact allows_point w v
  | range r => rfl
  | empty => exact h.elim
  | any => exact h.elim

theorem good_toR (c : CM) (h : PieceOK c) : goodR (toR c) := by
  cases c with
  | ver w => exact good_point w h
  | range r => exact h.1
  | empty => exact h.elim
  | any => exact h.elim

theorem slowerC_toR (p q : CM) (hp : PieceOK p) (hq : PieceOK q) (h : slowerC p q = true) :
    slower (toR p) (toR q) = true := by
  cases p <;> cases q <;> (try exact hp.elim) <;> (try exact hq.elim)
  · rename_i a b
    simp only [slowerC, beq_iff_eq] at h
    simp [toR, pointR, slower, h]
  · rename_i a r
    apply slowerVR_single
    revert h
    simp only [slowerC, slowerVR, toR]
    cases r.lo <;> simp
  · rename_i r b
    apply slowerRV_single
    revert h
    simp only [slowerC, slowerRV, toR]
    cases r.hi <;> simp
  · exact h

theorem sorted_toR : ∀ (ps : List CM), (∀ p ∈ ps, PieceOK p) → ChainA ps → SortedR (ps.map toR)
  | [], _, _ => trivial
  | [_], _, _ => trivial
  | p :: q :: rest, oks, ⟨⟨s, _⟩, chain⟩ =>
    ⟨slowerC_toR p q (oks p List.mem_cons_self) (oks q (by simp)) s,
      sorted_toR (q :: rest) (fun x hx => oks x (List.mem_cons_of_mem _ hx)) chain⟩

theorem any_congr_mem {α : Type} : ∀ (l : List α) (f g : α → Bool), (∀ x ∈ l, f x = g x) → l.any f = l.any g
  | [], _, _, _ => rfl
  | x :: xs, f, g, h => by
    simp only [List.any_cons, h x List.mem_cons_self,
      any_congr_mem xs f g (fun y hy => h y (List.mem_cons_of_mem _ hy))]

theorem toRs_good (g : GM) (hg : ValidG g) : (∀ r ∈ toRs g, goodR r) ∧ SortedR (toRs g) ∧
    ∀ v, allowsL (toRs g) v = allowsG g v := by
  match g, hg with
  | .one .empty, _ => exact ⟨by simp [toRs], trivial, fun v => rfl⟩
  | .one (.ver w), hw =>
    refine ⟨by simpa [toRs] using good_point w hw, trivial, fun v => ?_⟩
    simp [toRs, allowsL, allowsG, allowsC, allows_point]
  | .one (.range r), hr =>
    have good : goodR r := hr
    exact ⟨by simpa [toRs] using good, trivial, fun v => by simp [toRs, allowsL, allowsG, allowsC]⟩
  | .union ps, ⟨_, oks, chain⟩ =>
    refine ⟨?_, sorted_toR ps oks chain, fun v => ?_⟩
    · intro r hr
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact good_toR c (oks c hc)
    · simp only [toRs, allowsL, allowsG, anyC, List.any_map]
      exact any_congr_mem ps _ _ (fun c hc => allows_toR c (oks c hc) v)

/-! ### `intersect/2` -/

theorem allowsR_congr (r : RM) (x v : VS) (e : vc x v = .eq) : allowsR r x = allowsR r v := by
  obtain ⟨lo, hi, il, ih⟩ := r
  hs_keys (okeys lo ++ okeys hi ++ [x.key, v.key])
  revert e
  cases lo <;> cases hi <;> cases il <;> cases ih <;>
    (try simp only [allowsR, lowOK, highOK]) <;> hs_rank <;> intro e <;> hs_omega

theorem vc_congr (w x v : VS) (e : vc x v = .eq) : (vc w x == .eq) = (vc w v == .eq) := by
  hs_keys [w.key, x.key, v.key]
  revert e
  hs_rank
  intro e
  rw [e]

theorem allowsC_congr (c : CM) (x v : VS) (e : vc x v = .eq) : allowsC c x = allowsC c v := by
  cases c with
  | empty => rfl
  | ver w => exact vc_congr w x v e
  | range r => exact allowsR_congr r x v e
  | any => rfl

theorem allowsG_congr (g : GM) (x v : VS) (e : vc x v = .eq) : allowsG g x = allowsG g v := by
  cases g with
  | one c => exact allowsC_congr c x v e
  | union ps =>
    simp only [allowsG, anyC]
    exact any_congr_mem ps _ _ (fun c _ => allowsC_congr c x v e)

/-- A version intersected with a constraint. -/
theorem allows_version_meet (g : GM) (x v : VS) :
    allowsG (if allowsG g x then .one (.ver x) else .one .empty) v = ((vc x v == .eq) && allowsG g v) := by
  by_cases e : vc x v = .eq
  · rw [← allowsG_congr g x v e]
    cases allowsG g x <;> simp [allowsG, allowsC, e]
  · have f : (vc x v == .eq) = false := by simpa using e
    cases allowsG g x <;> simp [allowsG, allowsC, f]

open Elixir.HexSolver in
theorem intersect_union_gm (ps : List CM) (hp : UnionOK ps) (b : GM) (hb : ValidG b) (n : Nat) :
    ∃ g : GM, Constraint.«intersect/2» (DT (n + (ps.length + (toRs b).length) + 2)) (unionL ps) b.term =
      .ok g.term ∧ ∀ v, allowsG g v = (anyC ps v && allowsG b v) := by
  obtain ⟨gp, sp, ap⟩ := toRs_good (.union ps) hp
  obtain ⟨gb, sb, ab⟩ := toRs_good b hb
  obtain ⟨g, hg, ag⟩ := do_intersect_spec (ps.length + (toRs b).length) (ps.map toR) (toRs b) []
    (by simp) gp sp gb sb (by simp) n
  refine ⟨g, ?_, fun v => ?_⟩
  · rw [intersect_union_code _ _ (ofTable_inner _ _), to_ranges_code _ (.union ps) hp, to_ranges_code _ b hb]
    exact hg
  · rw [ag, ab]
    have := ap v
    simp only [toRs] at this
    simp [anyC, this, allowsG]

open Elixir.HexSolver in
/-- `intersect/2` on two constraints, from some call depth on. -/
theorem intersect_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«intersect/2» (DT (n + K)) a.term b.term = .ok g.term ∧
      ∀ v, allowsG g v = (allowsG a v && allowsG b v) := by
  match a, ha, b, hb with
  | .one .empty, _, b, _ =>
    exact ⟨1, fun n => ⟨.one .empty, intersect_empty_code _ _ (ofTable_inner _ _) _, fun v => rfl⟩⟩
  | .one (.ver x), _, b, _ =>
    refine ⟨2, fun n => ⟨if allowsG b x then .one (.ver x) else .one .empty, ?_, fun v => allows_version_meet b x v⟩⟩
    rw [intersect_ver_code (DT (n + 2)) (DT (n + 1)) (ofTable_inner _ _) x b.term (allowsG b x)
      (allowsG_code n b x)]
    cases allowsG b x <;> rfl
  | .one .any, ha, _, _ => exact ha.elim
  | .one (.range l), _, .one .empty, _ =>
    exact ⟨1, fun n => ⟨.one .empty, intersect_range_empty_code _ _ (ofTable_inner _ _) l,
      fun v => by simp [allowsG, allowsC]⟩⟩
  | .one (.range l), _, .one (.ver x), _ =>
    refine ⟨1, fun n => ⟨if allowsR l x then .one (.ver x) else .one .empty, ?_, fun v => ?_⟩⟩
    · rw [intersect_range_ver_code _ _ (ofTable_inner _ _)]
      cases allowsR l x <;> rfl
    · exact (allows_version_meet (.one (.range l)) x v).trans (Bool.and_comm _ _)
  | .one (.range l), hl, .one (.range r), hr =>
    obtain ⟨c, hc, -⟩ := intersect_model l r (0, 0, 0, .nil) hl.1 hr.1
    refine ⟨1, fun n => ⟨.one c, intersect_code _ _ (ofTable_inner _ _) l r c hc, fun v => ?_⟩⟩
    obtain ⟨c', hc', m⟩ := intersect_model l r v hl.1 hr.1
    rw [hc] at hc'
    cases hc'
    exact m
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), hl, .union ps, hp =>
    refine ⟨ps.length + 4, fun n => ?_⟩
    obtain ⟨g, hg, ag⟩ := intersect_union_gm ps hp (.one (.range l)) hl n
    refine ⟨g, ?_, fun v => ?_⟩
    · rw [show n + (ps.length + 4) = (n + (ps.length + (toRs (.one (.range l))).length) + 2) + 1 by
        simp [toRs]; omega]
      rw [intersect_range_union_code _ _ (ofTable_inner _ _)]
      exact hg
    · rw [ag, Bool.and_comm]
      rfl
  | .union ps, hp, b, hb =>
    refine ⟨ps.length + (toRs b).length + 2, fun n => ?_⟩
    obtain ⟨g, hg, ag⟩ := intersect_union_gm ps hp b hb n
    refine ⟨g, ?_, ag⟩
    rw [show n + (ps.length + (toRs b).length + 2) = n + (ps.length + (toRs b).length) + 2 by omega]
    exact hg

theorem intersect_allows_any (left right version : Term)
    (requires : «intersect_allows_any:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_allows_any:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  simp only [«intersect_allows_any:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw⟩ := version_vs hv
  obtain ⟨K, hK⟩ := intersect_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, ag⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «intersect_allows_any:ensures/3», ha, hb, hw, bind, Except.bind, hg,
    allowsG_code, ag, andAlso_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

end HexSolverLaws
