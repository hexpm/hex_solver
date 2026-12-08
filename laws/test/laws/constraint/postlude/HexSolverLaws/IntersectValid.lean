module

public import Lynx
public import HexSolverLaws.Valid

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.intersect/2` returns valid constraints. Intersecting two
ranges gives a range within both, so `do_intersect/3` keeps each intersection
apart from the next: a later one starts at or above the current heads of both
lists, which are apart from the range the earlier one ended in.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-! ### The intersection of two ranges -/

theorem low_sel (l r : RM) (q : RM) (hq : q = l ∨ q = r) :
    loGE ⟨if alower l r then r.lo else l.lo, none, if alower l r then r.il else l.il, false⟩ q = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo')
  rcases hq with rfl | rfl <;>
  split <;> rename_i hal <;> revert hal <;> cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    (try simp only [alower, loGE]) <;> hs_rank <;> intro hal <;> hs_omega

theorem high_sel (l r : RM) (q : RM) (hq : q = l ∨ q = r) :
    hiLE ⟨none, if ahigher l r then r.hi else l.hi, false, if ahigher l r then r.ih else l.ih⟩ q = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi')
  rcases hq with rfl | rfl <;>
  split <;> rename_i hah <;> revert hah <;> cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, hiLE]) <;> hs_rank <;> intro hah <;> hs_omega

/-- The minimum of a range and the maximum of a range it isn't strictly lower than. -/
theorem valid_cross (a b : RM) (s : slower a b = false) : validR ⟨b.lo, a.hi, b.il, a.ih⟩ = true := by
  obtain ⟨lo, hi, il, ih⟩ := a
  obtain ⟨lo', hi', il', ih'⟩ := b
  hs_keys (okeys hi ++ okeys lo')
  revert s
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;> (try simp only [slower, validR]) <;> hs_rank <;>
    intro s <;> hs_omega

theorem valid_sel (l r : RM) (lv : validR l = true) (rv : validR r = true) (s1 : slower l r = false)
    (s2 : slower r l = false) :
    validR ⟨if alower l r then r.lo else l.lo, if ahigher l r then r.hi else l.hi,
      if alower l r then r.il else l.il, if ahigher l r then r.ih else l.ih⟩ = true := by
  cases alower l r <;> cases ahigher l r <;> simp only [Bool.false_eq_true, ite_true, ite_false]
  · exact lv
  · exact valid_cross r l s2
  · exact valid_cross l r s1
  · exact rv

theorem hiLE_eq (a b : VS) (e : vc a b = .eq) (lo : Option VS) (il ih : Bool) (q : RM) :
    hiLE ⟨lo, some a, il, ih⟩ q = hiLE ⟨lo, some b, il, ih⟩ q := by
  obtain ⟨lo', hi', il', ih'⟩ := q
  cases hi' with
  | none => rfl
  | some x =>
    hs_keys [a.key, b.key, x.key]
    revert e
    simp only [hiLE]
    hs_rank
    intro e
    hs_omega

theorem hiLE_none (x y q : RM) (hx : x.hi = none) (hy : y.hi = none) : hiLE x q = hiLE y q := by
  obtain ⟨lo, hi, il, ih⟩ := x
  obtain ⟨lo', hi', il', ih'⟩ := y
  simp only at hx hy
  subst hx hy
  obtain ⟨lo'', hi'', il'', ih''⟩ := q
  cases hi'' <;> rfl

theorem loGE_none (x y q : RM) (hx : x.lo = none) (hy : y.lo = none) : loGE x q = loGE y q := by
  obtain ⟨lo, hi, il, ih⟩ := x
  obtain ⟨lo', hi', il', ih'⟩ := y
  simp only at hx hy
  subst hx hy
  obtain ⟨lo'', hi'', il'', ih''⟩ := q
  cases lo'' <;> rfl

/-- A nonempty intersection of two ranges is a valid piece within both. -/
theorem intersect_out (l r : RM) (gl : goodR l) (gr : goodR r) (c : CM) (hc : intersectR l r = some c)
    (ne : c ≠ .empty) :
    OutP c ∧ hiLE (toR c) l = true ∧ hiLE (toR c) r = true ∧ loGE (toR c) l = true ∧ loGE (toR c) r = true := by
  have ac : AccOK c := by
    rcases intersect_acc l r c hc gl gr with h | h
    · exact absurd h ne
    · exact h
  have lo1 := low_sel l r l (.inl rfl)
  have lo2 := low_sel l r r (.inr rfl)
  have hi1 := high_sel l r l (.inl rfl)
  have hi2 := high_sel l r r (.inr rfl)
  unfold intersectR at hc
  split at hc
  · cases hc; exact absurd rfl ne
  rename_i hs
  have s1 : slower l r = false := by cases h : slower l r <;> simp_all
  have s2 : slower r l = false := by cases h : slower r l <;> simp_all
  have cv := valid_sel l r gl.1 gr.1 s1 s2
  generalize (if alower l r then r.lo else l.lo) = mn at *
  generalize (if alower l r then r.il else l.il) = imn at *
  generalize (if ahigher l r then r.hi else l.hi) = mx at *
  generalize (if ahigher l r then r.ih else l.ih) = imx at *
  cases mn <;> cases mx <;> simp only [Option.some.injEq] at hc
  · subst hc
    refine ⟨⟨ac, rfl⟩, ?_, ?_, ?_, ?_⟩
    · rw [hiLE_none _ ⟨none, none, false, imx⟩ l rfl rfl]; exact hi1
    · rw [hiLE_none _ ⟨none, none, false, imx⟩ r rfl rfl]; exact hi2
    · rw [loGE_none _ ⟨none, none, imn, false⟩ l rfl rfl]; exact lo1
    · rw [loGE_none _ ⟨none, none, imn, false⟩ r rfl rfl]; exact lo2
  · subst hc; exact ⟨⟨ac, cv⟩, hi1, hi2, lo1, lo2⟩
  · subst hc; exact ⟨⟨ac, cv⟩, hi1, hi2, lo1, lo2⟩
  · rename_i a b
    split at hc
    · rename_i e
      split at hc
      · rename_i flags
        cases hc
        simp only [beq_iff_eq] at e
        simp only [Bool.and_eq_true] at flags
        obtain ⟨rfl, rfl⟩ := flags
        refine ⟨⟨ac, (good_point a ac).1⟩, ?_, ?_, lo1, lo2⟩
        · simp only [toR, pointR]; rw [hiLE_eq a b e]; exact hi1
        · simp only [toR, pointR]; rw [hiLE_eq a b e]; exact hi2
      · cases hc
    · cases hc; exact ⟨⟨ac, cv⟩, hi1, hi2, lo1, lo2⟩

/-! ### `do_intersect/3` -/

/-- The last piece of the result is apart from any range starting at or above
the heads of both lists. -/
def Above (p : CM) (l r : RM) : Prop := ∀ c : RM, loGE c l = true → loGE c r = true → apartR (toR p) c = true

theorem above_next_l (p : CM) (l l' r : RM) (h : Above p l r) (lv : validR l = true) (a : apartR l l' = true) :
    Above p l' r :=
  fun c h1 h2 => h c (loGE_trans c l' l h1 (apart_loGE l l' lv a)) h2

theorem above_next_r (p : CM) (l r r' : RM) (h : Above p l r) (rv : validR r = true) (a : apartR r r' = true) :
    Above p l r' :=
  fun c h1 h2 => h c h1 (loGE_trans c r' r h2 (apart_loGE r r' rv a))

/-- The heads after an intersection, given the facts about the rest of the lists. -/
def NextAbove (p : CM) (L R : List RM) : Prop := ∀ l ∈ L.head?, ∀ r ∈ R.head?, Above p l r

theorem pushC_chain (c : CM) (acc : List CM) (ne : c ≠ .empty)
    (chain : ChainR (acc.reverse.map toR)) (h : ∀ p ∈ acc.head?, apartR (toR p) (toR c) = true) :
    ChainR ((pushC c acc).reverse.map toR) := by
  have e : pushC c acc = c :: acc := by cases c <;> first | rfl | exact absurd rfl ne
  rw [e, List.reverse_cons, List.map_append]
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

/-- `do_intersect/3` on ordered lists of good ranges returns a valid constraint. -/
theorem do_intersect_valid : ∀ (k : Nat) (L R : List RM) (acc : List CM), L.length + R.length ≤ k →
    (∀ r ∈ L, goodR r) → ChainR L → (∀ r ∈ R, goodR r) → ChainR R → (∀ c ∈ acc, OutP c) →
    ChainR (acc.reverse.map toR) → (∀ p ∈ acc.head?, NextAbove p L R) →
    ∀ n, ∃ g : GM, Elixir.HexSolver.Constraint.«do_intersect/3» (DT (n + k + 1)) (Term.list (L.map RM.term))
        (Term.list (R.map RM.term)) (Term.list (acc.map CM.term)) = .ok g.term ∧ ValidO g
  | k, [], R, acc, _, _, _, _, _, ok, chain, _, n =>
    ⟨fromL acc.reverse, do_intersect_done _ _ (ofTable_inner _ _) [] R acc (.inl rfl) (fun c hc => (ok c hc).1) _ rfl,
      fromL_valid _ (fun c hc => ok c (List.mem_reverse.mp hc)) chain⟩
  | k, l :: L, [], acc, _, _, _, _, _, ok, chain, _, n =>
    ⟨fromL acc.reverse, do_intersect_done _ _ (ofTable_inner _ _) (l :: L) [] acc (.inr rfl)
      (fun c hc => (ok c hc).1) _ rfl, fromL_valid _ (fun c hc => ok c (List.mem_reverse.mp hc)) chain⟩
  | 0, l :: L, r :: R, _, hk, _, _, _, _, _, _, _, _ => by simp at hk
  | k + 1, l :: L, r :: R, acc, hk, gL, cL, gR, cR, ok, chain, above, n => by
    have gl := gL l List.mem_cons_self
    have gr := gR r List.mem_cons_self
    obtain ⟨c, hc, -⟩ := intersect_model l r (0, 0, 0, .nil) gl.1 gr.1
    have step := do_intersect_step (DT (n + (k + 1) + 1)) (DT (n + k + 1)) (DT (n + k))
      (ofTable_inner _ _) (ofTable_inner _ _) l r c hc L R acc
    rw [step]
    simp only [List.length_cons] at hk
    have gL' : ∀ x ∈ L, goodR x := fun x hx => gL x (List.mem_cons_of_mem _ hx)
    have gR' : ∀ x ∈ R, goodR x := fun x hx => gR x (List.mem_cons_of_mem _ hx)
    have ok' : ∀ x ∈ pushC c acc, OutP x := by
      intro x hx
      cases c <;> simp only [pushC, List.mem_cons] at hx
      all_goals first
        | exact ok x hx
        | (rcases hx with rfl | hx
           · exact (intersect_out l r gl gr _ hc (by simp)).1
           · exact ok x hx)
    have chain' : ChainR ((pushC c acc).reverse.map toR) := by
      by_cases e : c = .empty
      · subst e; exact chain
      · obtain ⟨-, -, -, h3, h4⟩ := intersect_out l r gl gr c hc e
        exact pushC_chain c acc e chain (fun p hp => above p hp l rfl r rfl (toR c) h3 h4)
    cases ah : ahigher r l
    · simp only [Bool.false_eq_true, ite_false]
      obtain ⟨g, hg, vg⟩ := do_intersect_valid k (l :: L) R (pushC c acc) (by simp; omega) gL cL gR'
        (chainR_tail cR) ok' chain' (fun p hp l' hl' r' hr' => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl'
          subst hl'
          match R, cR, hr' with
          | r2 :: R', ⟨a, _⟩, hr' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr'
            subst hr'
            by_cases e : c = .empty
            · subst e
              exact above_next_r p l r r2 (above p hp l rfl r rfl) gr.1 a
            · obtain ⟨-, -, h2, -, -⟩ := intersect_out l r gl gr c hc e
              have pe : pushC c acc = c :: acc := by cases c <;> first | rfl | exact absurd rfl e
              rw [pe] at hp
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
              subst hp
              exact fun x _ hx => apart_mono r r2 (toR c) x a h2 hx) n
      exact ⟨g, hg, vg⟩
    · simp only [ite_true]
      obtain ⟨g, hg, vg⟩ := do_intersect_valid k L (r :: R) (pushC c acc) (by simp; omega) gL'
        (chainR_tail cL) gR cR ok' chain' (fun p hp l' hl' r' hr' => by
          simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hr'
          subst hr'
          match L, cL, hl' with
          | l2 :: L', ⟨a, _⟩, hl' =>
            simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hl'
            subst hl'
            by_cases e : c = .empty
            · subst e
              exact above_next_l p l l2 r (above p hp l rfl r rfl) gl.1 a
            · obtain ⟨-, h1, -, -, -⟩ := intersect_out l r gl gr c hc e
              have pe : pushC c acc = c :: acc := by cases c <;> first | rfl | exact absurd rfl e
              rw [pe] at hp
              simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hp
              subst hp
              exact fun x hx _ => apart_mono l l2 (toR c) x a h1 hx) n
      exact ⟨g, hg, vg⟩

/-! ### `intersect/2` -/

theorem toRs_chain (g : GM) (hg : ValidG g) : ChainR (toRs g) := by
  match g, hg with
  | .one .empty, _ => trivial
  | .one (.ver _), _ => trivial
  | .one (.range _), _ => trivial
  | .union ps, ⟨_, oks, chain⟩ => exact chainA_chainR ps oks chain

open Elixir.HexSolver in
theorem intersect_union_valid (ps : List CM) (hp : UnionOK ps) (b : GM) (hb : ValidG b) (n : Nat) :
    ∃ g : GM, Constraint.«intersect/2» (DT (n + (ps.length + (toRs b).length) + 2)) (unionL ps) b.term =
      .ok g.term ∧ ValidO g := by
  obtain ⟨gp, -, -⟩ := toRs_good (.union ps) hp
  obtain ⟨gb, -, -⟩ := toRs_good b hb
  obtain ⟨g, hg, vg⟩ := do_intersect_valid (ps.length + (toRs b).length) (ps.map toR) (toRs b) []
    (by simp) gp (toRs_chain (.union ps) hp) gb (toRs_chain b hb) (by simp) trivial (by simp) n
  refine ⟨g, ?_, vg⟩
  rw [intersect_union_code _ _ (ofTable_inner _ _), to_ranges_code _ (.union ps) hp, to_ranges_code _ b hb]
  exact hg

/-- The intersection of two ranges as a constraint. -/
theorem intersect_one_valid (l r : RM) (gl : goodR l) (gr : goodR r) (c : CM) (hc : intersectR l r = some c) :
    ValidO (.one c) := by
  by_cases e : c = .empty
  · subst e; exact .inl trivial
  obtain ⟨⟨ac, cv⟩, -⟩ := intersect_out l r gl gr c hc e
  cases c with
  | ver a => exact .inl ac
  | range x => exact .inl ⟨cv, ac⟩
  | any => exact .inr rfl
  | empty => exact absurd rfl e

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
    obtain ⟨c, hc, -⟩ := intersect_model l r (0, 0, 0, .nil) hl.1 hr.1
    exact ⟨1, fun n => ⟨.one c, intersect_code _ _ (ofTable_inner _ _) l r c hc, intersect_one_valid l r hl hr c hc⟩⟩
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), hl, .union ps, hp =>
    refine ⟨ps.length + 4, fun n => ?_⟩
    obtain ⟨g, hg, vg⟩ := intersect_union_valid ps hp (.one (.range l)) hl n
    refine ⟨g, ?_, vg⟩
    rw [show n + (ps.length + 4) = (n + (ps.length + (toRs (.one (.range l))).length) + 2) + 1 by
      simp [toRs]; omega]
    rw [intersect_range_union_code _ _ (ofTable_inner _ _)]
    exact hg
  | .union ps, hp, b, hb =>
    refine ⟨ps.length + (toRs b).length + 2, fun n => ?_⟩
    obtain ⟨g, hg, vg⟩ := intersect_union_valid ps hp b hb n
    refine ⟨g, ?_, vg⟩
    rw [show n + (ps.length + (toRs b).length + 2) = n + (ps.length + (toRs b).length) + 2 by omega]
    exact hg

theorem intersect_valid (left right : Term)
    (requires : «intersect_valid:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  simp only [«intersect_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K, hK⟩ := intersect_valid_gm a b va vb
  refine ⟨K, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  simp only [Lynx.apply_eq, «intersect_valid:ensures/2», ha, hb, bind, Except.bind, hg]
  exact valid_ok g vg

end HexSolverLaws
