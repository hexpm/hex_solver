module

public import Lynx
public import HexSolverLaws.Valid

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.intersect/2` returns valid constraints. Intersecting two
ranges gives a piece in canonical form within both, so `do_intersect/3` keeps
a version between each intersection and the next: a later one lies within the
current heads of both lists, and one of them is above a version above the
earlier one.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- The intersection of two ranges is empty or a piece in canonical form. -/
theorem intersectR_canon (l r : RM) (c : CM) (hc : intersectR l r = some c) (lk : l.ok) (rk : r.ok) :
    c = .empty ∨ CanonP c := by
  unfold intersectR at hc
  split at hc
  · left; simp at hc; exact hc.symm
  · simp only [Option.some.injEq] at hc
    subst hc
    exact normR_canonP _ ⟨by dsimp only; split <;> first | exact rk.1 | exact lk.1,
      by dsimp only; split <;> first | exact rk.2 | exact lk.2⟩

theorem pushC_canon {c : CM} (h : CanonP c) (acc : List CM) : pushC c acc = c :: acc := by
  cases c <;> first | rfl | exact h.elim

theorem chain_snoc (acc : List CM) (c : CM) (chain : ChainR (acc.reverse.map toR))
    (h : ∀ p ∈ acc.head?, GapR (toR p) (toR c)) : ChainR ((c :: acc).reverse.map toR) := by
  rw [List.reverse_cons, List.map_append]
  refine chainR_append _ _ chain ?_ ?_
  · trivial
  intro x hx y hy
  simp only [List.map_cons, List.map_nil, List.head?_cons, Option.mem_def, Option.some.injEq] at hy
  subst hy
  cases acc with
  | nil => simp at hx
  | cons p rest =>
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.getLast?_append,
      List.getLast?_singleton, Option.mem_def, Option.some_or, Option.some.injEq] at hx
    subst hx
    exact h p rfl

/-! ### `do_intersect/3` -/

/-- The last piece of the result is below a version that one of the heads of
the lists is above. -/
def LastBelow (p : CM) (l r : RM) : Prop := ∃ g, VOK g ∧ BelowR (toR p) g ∧ (AboveR l g ∨ AboveR r g)

/-- `do_intersect/3` on ordered lists of ranges returns a valid constraint. -/
theorem do_intersect_valid : ∀ (k : Nat) (L R : List RM) (acc : List CM), L.length + R.length ≤ k →
    (∀ r ∈ L, okR r ∧ NonE r) → ChainR L → (∀ r ∈ R, okR r ∧ NonE r) → ChainR R → (∀ c ∈ acc, CanonP c) →
    ChainR (acc.reverse.map toR) → (∀ p ∈ acc.head?, ∀ l ∈ L.head?, ∀ r ∈ R.head?, LastBelow p l r) →
    ∀ n, ∃ g : GM, Elixir.HexSolver.Constraint.«do_intersect/3» (DT (n + k + 2)) (Term.list (L.map RM.term))
        (Term.list (R.map RM.term)) (Term.list (acc.map CM.term)) = .ok g.term ∧ ValidO g
  | k, [], R, acc, _, _, _, _, _, ok, chain, _, n =>
    ⟨fromL acc.reverse, do_intersect_done _ _ (ofTable_inner _ _) [] R acc (.inl rfl)
      (fun c hc => canonP_acc (ok c hc)) (n + k) rfl,
      fromL_valid _ (fun c hc => canonP_partC (ok c (List.mem_reverse.mp hc))) chain⟩
  | k, l :: L, [], acc, _, _, _, _, _, ok, chain, _, n =>
    ⟨fromL acc.reverse, do_intersect_done _ _ (ofTable_inner _ _) (l :: L) [] acc (.inr rfl)
      (fun c hc => canonP_acc (ok c hc)) (n + k) rfl,
      fromL_valid _ (fun c hc => canonP_partC (ok c (List.mem_reverse.mp hc))) chain⟩
  | 0, l :: L, r :: R, _, hk, _, _, _, _, _, _, _, _ => by simp at hk
  | k + 1, l :: L, r :: R, acc, hk, gL, cL, gR, cR, ok, chain, above, n => by
    have gl := gL l List.mem_cons_self
    have gr := gR r List.mem_cons_self
    obtain ⟨c, hc, -⟩ := intersect_model l r minV minV_ok gl.1.2 gr.1.2
    have model : ∀ v, VOK v → allowsC c v = (allowsR l v && allowsR r v) := by
      intro v hv
      obtain ⟨c', hc', m⟩ := intersect_model l r v hv gl.1.2 gr.1.2
      rw [hc] at hc'
      cases hc'
      exact m
    have cc := intersectR_canon l r c hc gl.1.2 gr.1.2
    have sub : CanonP c → SubR (toR c) l ∧ SubR (toR c) r := fun h =>
      ⟨fun v hv av => by
        rw [allows_toR' c (canonP_isPiece h), model v hv, Bool.and_eq_true] at av; exact av.1,
       fun v hv av => by
        rw [allows_toR' c (canonP_isPiece h), model v hv, Bool.and_eq_true] at av; exact av.2⟩
    have ok' : ∀ x ∈ pushC c acc, CanonP x := by
      rcases cc with rfl | h
      · exact ok
      · intro x hx
        rw [pushC_canon h] at hx
        rcases List.mem_cons.mp hx with rfl | hx
        · exact h
        · exact ok x hx
    have chain' : ChainR ((pushC c acc).reverse.map toR) := by
      rcases cc with rfl | h
      · exact chain
      · rw [pushC_canon h]
        refine chain_snoc acc c chain (fun p hp => ?_)
        obtain ⟨g, hg, bl, ab⟩ := above p hp l rfl r rfl
        refine ⟨g, hg, bl, ?_⟩
        rcases ab with ab | ab
        · exact fun v hv av => ab v hv ((sub h).1 v hv av)
        · exact fun v hv av => ab v hv ((sub h).2 v hv av)
    have step := do_intersect_step (DT (n + (k + 1) + 2)) (DT (n + k + 2)) (DT (n + k + 1))
      (ofTable_inner _ _) (ofTable_inner _ _) l r gl.1.2 gr.1.2 c hc L R acc
    rw [step]
    simp only [List.length_cons] at hk
    cases ah : ahigher r l
    · simp only [Bool.false_eq_true, ite_false]
      exact do_intersect_valid k (l :: L) R (pushC c acc) (by simp; omega) gL cL
        (fun x hx => gR x (List.mem_cons_of_mem _ hx)) (chainR_tail cR) ok' chain' (fun p hp l' hl' r' hr' => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl'
          subst hl'
          match R, cR, hr' with
          | r2 :: R', ⟨a, _⟩, hr' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr'
            subst hr'
            rcases cc with rfl | h
            · obtain ⟨g, hg, bl, ab⟩ := above p hp l rfl r rfl
              refine ⟨g, hg, bl, ?_⟩
              rcases ab with ab | ab
              · exact .inl ab
              · exact .inr (above_next ab gr.2 a)
            · rw [pushC_canon h] at hp
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
              subst hp
              obtain ⟨g, hg, bl, ab⟩ := a
              exact ⟨g, hg, fun v hv av => bl v hv ((sub h).2 v hv av), .inr ab⟩) n
    · simp only [ite_true]
      exact do_intersect_valid k L (r :: R) (pushC c acc) (by simp; omega)
        (fun x hx => gL x (List.mem_cons_of_mem _ hx)) (chainR_tail cL) gR cR ok' chain' (fun p hp l' hl' r' hr' => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr'
          subst hr'
          match L, cL, hl' with
          | l2 :: L', ⟨a, _⟩, hl' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl'
            subst hl'
            rcases cc with rfl | h
            · obtain ⟨g, hg, bl, ab⟩ := above p hp l rfl r rfl
              refine ⟨g, hg, bl, ?_⟩
              rcases ab with ab | ab
              · exact .inl (above_next ab gl.2 a)
              · exact .inr ab
            · rw [pushC_canon h] at hp
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
              subst hp
              obtain ⟨g, hg, bl, ab⟩ := a
              exact ⟨g, hg, fun v hv av => bl v hv ((sub h).1 v hv av), .inl ab⟩) n

/-! ### `intersect/2` -/

theorem toRs_ne (g : GM) (hg : ValidG g) : ∀ r ∈ toRs g, NonE r := by
  match g, hg with
  | .one .empty, _ => simp [toRs]
  | .one (.ver w), hw =>
    intro r hr
    simp only [toRs, List.mem_singleton] at hr
    subst hr
    exact canonP_nonE (c := .ver w) hw
  | .one (.range r), hr =>
    intro x hx
    simp only [toRs, List.mem_singleton] at hx
    subst hx
    exact canonP_nonE (c := .range x) hr
  | .union ps, ⟨_, oks, _⟩ =>
    intro r hr
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
    exact canonP_nonE (pieceOK_canonP (oks c hc))

theorem toRs_chain (g : GM) (hg : ValidG g) : ChainR (toRs g) := by
  match g, hg with
  | .one .empty, _ => trivial
  | .one (.ver _), _ => trivial
  | .one (.range _), _ => trivial
  | .union ps, ⟨_, oks, chain⟩ => exact chainA_chainR ps (fun p hp => pieceOK_canonP (oks p hp)) chain

theorem toRs_ok (g : GM) (hg : ValidG g) : ∀ r ∈ toRs g, okR r ∧ NonE r :=
  fun r hr => ⟨(toRs_good g hg).1 r hr, toRs_ne g hg r hr⟩

open Elixir.HexSolver in
theorem intersect_union_valid (ps : List CM) (hp : UnionOK ps) (b : GM) (hb : ValidG b) (n : Nat) :
    ∃ g : GM, Constraint.«intersect/2» (DT (n + (ps.length + (toRs b).length) + 3)) (unionL ps) b.term =
      .ok g.term ∧ ValidO g := by
  obtain ⟨g, hg, vg⟩ := do_intersect_valid (ps.length + (toRs b).length) (ps.map toR) (toRs b) []
    (by simp) (toRs_ok (.union ps) hp) (toRs_chain (.union ps) hp) (toRs_ok b hb) (toRs_chain b hb) (by simp)
    trivial (by simp) n
  refine ⟨g, ?_, vg⟩
  rw [intersect_union_code _ _ (ofTable_inner _ _), to_ranges_code _ (.union ps) hp, to_ranges_code _ b hb]
  exact hg

open Elixir.HexSolver in
/-- `intersect/2` on two constraints returns a valid constraint, from some call depth on. -/
theorem intersect_valid_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«intersect/2» (DT (n + K)) a.term b.term = .ok g.term ∧ ValidO g := by
  match a, ha, b, hb with
  | .one .empty, _, b, _ =>
    exact ⟨1, fun n => ⟨.one .empty, intersect_empty_code _ _ (ofTable_inner _ _) _, .inl trivial⟩⟩
  | .one (.ver x), hx, b, _ =>
    refine ⟨2, fun n => ⟨if allowsG b x then .one (.ver x) else .one .empty, ?_, ?_⟩⟩
    · rw [intersect_ver_code (DT (n + 2)) (DT (n + 1)) (ofTable_inner _ _) x b.term (allowsG b x)
        (allowsG_code n b x)]
      cases allowsG b x <;> rfl
    · cases allowsG b x
      · exact .inl trivial
      · exact .inl hx
  | .one .any, ha, _, _ => exact ha.elim
  | .one (.range l), _, .one .empty, _ =>
    exact ⟨1, fun n => ⟨.one .empty, intersect_range_empty_code _ _ (ofTable_inner _ _) l, .inl trivial⟩⟩
  | .one (.range l), _, .one (.ver x), hx =>
    refine ⟨1, fun n => ⟨if allowsR l x then .one (.ver x) else .one .empty, ?_, ?_⟩⟩
    · rw [intersect_range_ver_code _ _ (ofTable_inner _ _)]
      cases allowsR l x <;> rfl
    · cases allowsR l x
      · exact .inl trivial
      · exact .inl hx
  | .one (.range l), hl, .one (.range r), hr =>
    obtain ⟨c, hc, -⟩ := intersect_model l r minV minV_ok hl.2 hr.2
    refine ⟨1, fun n => ⟨.one c, intersect_code _ _ (ofTable_inner _ _) l r c hl.2 hr.2 hc, ?_⟩⟩
    rcases intersectR_canon l r c hc hl.2 hr.2 with rfl | h
    · exact .inl trivial
    · exact .inl (canonP_validG h)
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), hl, .union ps, hp =>
    refine ⟨ps.length + 5, fun n => ?_⟩
    obtain ⟨g, hg, vg⟩ := intersect_union_valid ps hp (.one (.range l)) hl n
    refine ⟨g, ?_, vg⟩
    rw [show n + (ps.length + 5) = (n + (ps.length + (toRs (.one (.range l))).length) + 3) + 1 by
      simp [toRs]; omega]
    rw [intersect_range_union_code _ _ (ofTable_inner _ _)]
    exact hg
  | .union ps, hp, b, hb =>
    refine ⟨ps.length + (toRs b).length + 3, fun n => ?_⟩
    obtain ⟨g, hg, vg⟩ := intersect_union_valid ps hp b hb n
    refine ⟨g, ?_, vg⟩
    rw [show n + (ps.length + (toRs b).length + 3) = n + (ps.length + (toRs b).length) + 3 by omega]
    exact hg

theorem intersect_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «intersect_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K, hK⟩ := intersect_valid_gm a b va vb
  refine ⟨K, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  simp only [Lynx.apply_eq, «intersect_valid:ensures/2», ha, hb, bind, Except.bind, hg]
  exact valid_ok _ g vg

end HexSolverLaws
