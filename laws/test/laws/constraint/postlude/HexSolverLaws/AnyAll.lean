module

public import HexSolverLaws.Range

@[expose] public section

open Lynx

/-!
Laws about `HexSolver.Constraint.allows_any?/2` and `allows_all?/2` on two
ranges, proven with the model in `HexSolverLaws.Range`. `allows_all?/2` is related to
the term equality of the results of `intersect/2` and `normalize/1`, which `ceq`
models. Both laws take ranges in the canonical form of `normalize/1`, which
`CanonR` models.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem allows_any_code (D : Dispatcher) (l r : RM) :
    Constraint.«allows_any?/2» D l.term r.term = .ok (boolT (!slower r l && !slower l r)) := by
  rw [Constraint.«allows_any?/2».eq_def]
  hs_maps
  simp only [Range.«strictly_higher?/2», slower_code]
  cases slower r l <;> cases slower l r <;> rfl

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem allows_all_code (D D' : Dispatcher) (hD : D.inner = some D') (l r : RM) :
    Constraint.«allows_all?/2» D l.term r.term = .ok (boolT (!alower r l && !ahigher r l)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [Constraint.«allows_all?/2»]
  hs_maps
  simp only [alower_code, ahigher_code]
  cases alower r l <;> cases ahigher r l <;> rfl

/-- Whether a model is the empty constraint. -/
def CM.isEmpty : CM → Bool
  | .empty => true
  | _ => false

/-- Term equality of two bounds. -/
def oeq : Option VS → Option VS → Bool
  | none, none => true
  | some a, some b => vc a b == .eq
  | _, _ => false

/-- Term equality of two ranges. -/
def req (x y : RM) : Bool := oeq x.lo y.lo && oeq x.hi y.hi && x.il == y.il && x.ih == y.ih

/-- The range `CM.any` stands for. -/
def RM.unbounded : RM := ⟨none, none, false, false, false⟩

/-- Term equality of two models. -/
def ceq : CM → CM → Bool
  | .empty, .empty => true
  | .ver a, .ver b => vc a b == .eq
  | .range x, .range y => req x y
  | .any, .any => true
  | .any, .range y => req .unbounded y
  | .range x, .any => req x .unbounded
  | _, _ => false

/-- Erlang's `==` holds between two terms. -/
abbrev teq (x y : Term) : Prop := Term.compare (Term.fuel x y) x y = .eq

theorem eq_code (x y : Term) : Erlang.erlang.«==/2» x y = .ok (if teq x y then Term.true else Term.false) := by
  simp [Erlang.erlang.«==/2»]

theorem teq_symm {x y : Term} (h : teq x y) : teq y x := by
  unfold teq at *; rw [Term.compare_swap, h]; rfl

theorem teq_congr {x y z : Term} (h : teq x y) : teq x z ↔ teq y z :=
  ⟨fun xz => Term.compare_eq_trans (teq_symm h) xz, fun yz => Term.compare_eq_trans h yz⟩

theorem teq_of_eq_code {x y : Term} {b : Bool} (h : Erlang.erlang.«==/2» x y = .ok (if b then Term.true else Term.false)) :
    teq x y ↔ b = true := by
  rw [eq_code] at h
  by_cases t : teq x y <;> cases b <;> simp_all <;> exact t

theorem bterm_teq (o o' : Option VS) : teq (bterm o) (bterm o') ↔ oeq o o' = true := by
  cases o with
  | none =>
    cases o' with
    | none => simp [oeq, teq]
    | some b =>
      obtain ⟨b1, b2, b3, q⟩ := b
      exact teq_of_eq_code (b := false) (nil_eq_ver b1 b2 b3 q)
  | some a =>
    obtain ⟨a1, a2, a3, p⟩ := a
    cases o' with
    | none => exact teq_of_eq_code (b := false) (ver_eq_nil a1 a2 a3 p)
    | some b =>
      obtain ⟨b1, b2, b3, q⟩ := b
      have := version_eq a1 a2 a3 p b1 b2 b3 q
      simp only [bterm, VS.term, oeq, vc, VS.key]
      apply teq_of_eq_code
      rw [this]
      by_cases e : tcmp (key a1 a2 a3 p) (key b1 b2 b3 q) = .eq <;> simp [e]

theorem boolT_teq (x y : Bool) : teq (boolT x) (boolT y) ↔ x = y := by
  cases x <;> cases y <;> simp [teq] <;> rw [Term.compare_step] <;> simp [Term.Compare.compareStep]

theorem teq_congr_right {x y z : Term} (h : teq y z) : teq x y ↔ teq x z :=
  ⟨fun xy => Term.compare_eq_trans xy h, fun xz => Term.compare_eq_trans xz (teq_symm h)⟩

theorem range_teq (x y : RM) : teq x.term y.term ↔ req x y = true := by
  rw [teq_congr (rm_std_eq x), teq_congr_right (rm_std_eq y)]
  obtain ⟨lo, hi, il, ih, -⟩ := x
  obtain ⟨lo', hi', il', ih', -⟩ := y
  simp only [req, Bool.and_eq_true, beq_iff_eq, ← bterm_teq]
  constructor
  · intro same
    have look := fun k => Term.lookup_of_map_compare_eq _ _ same k
    have mn := look (.atom "min")
    have mx := look (.atom "max")
    have im := look (.atom "include_min")
    have iM := look (.atom "include_max")
    simp only [Term.mapLookup, List.find?_cons, Term.equalExact_eq_decide,
      Term.compareExact_atoms] at mn mx im iM
    simp only [Std.LawfulEqOrd.compare_eq_iff_eq, String.reduceEq, decide_false, decide_true,
      Option.map_some, Option.rel_some_some] at mn mx im iM
    exact ⟨⟨⟨mn, mx⟩, (boolT_teq _ _).mp im⟩, (boolT_teq _ _).mp iM⟩
  · rintro ⟨⟨⟨hlo, hhi⟩, rfl⟩, rfl⟩
    apply Term.map_compare_eq_of_lookup
    intro k
    simp only [Term.mapLookup, List.find?_cons]
    repeat' split
    all_goals first
      | exact Option.Rel.none
      | exact Option.Rel.some (Term.compare_self _)
      | exact Option.Rel.some hlo
      | exact Option.Rel.some hhi
      | (simp_all; done)
    all_goals done

theorem struct_ne (a b : List (Term × Term)) (s t : String)
    (ha : Term.mapLookup a (.atom "__struct__") = some (.atom s))
    (hb : Term.mapLookup b (.atom "__struct__") = some (.atom t)) (ne : s ≠ t) :
    ¬ teq (.map a) (.map b) := by
  intro h
  have look := Term.lookup_of_map_compare_eq a b h (.atom "__struct__")
  rw [ha, hb, Option.rel_some_some, Term.compare_step] at look
  simp [Term.Compare.compareStep] at look
  exact ne look

theorem any_teq : teq CM.any.term RM.unbounded.term := by
  simp only [RM.unbounded, RM.term, RM.entries, Bool.false_eq_true, ↓reduceIte]
  apply Term.map_compare_eq_of_lookup
  intro k
  simp only [Term.mapLookup, List.find?_cons]
  repeat' split
  all_goals first
    | exact Option.Rel.none
    | exact Option.Rel.some (Term.compare_self _)
    | (simp_all; done)

macro "hs_struct" : tactic => `(tactic| (apply struct_ne <;> (try (rw [rm_struct]; done)) <;>
  (try simp [Term.mapLookup]) <;> (try rfl) <;> decide))

theorem ceq_teq : ∀ c d : CM, teq c.term d.term ↔ ceq c d = true
  | .empty, .empty => iff_of_true (Term.compare_self _) rfl
  | .any, .any => iff_of_true (Term.compare_self _) rfl
  | .ver _, .ver _ => bterm_teq (some _) (some _)
  | .range _, .range _ => range_teq _ _
  | .any, .range _ => (teq_congr any_teq).trans (range_teq _ _)
  | .range _, .any => (teq_congr_right any_teq).trans (range_teq _ _)
  | .empty, .ver _ | .empty, .range _ | .empty, .any | .ver _, .empty | .ver _, .range _ | .ver _, .any
  | .range _, .empty | .range _, .ver _ | .any, .empty | .any, .ver _ =>
    iff_of_false (by hs_struct) (by simp [ceq])

theorem ceq_code (c d : CM) : Erlang.erlang.«==/2» c.term d.term = .ok (boolT (ceq c d)) := by
  rw [eq_code]
  have := ceq_teq c d
  by_cases t : teq c.term d.term <;> cases h : ceq c d <;> simp_all

theorem vs_of_oeq {a b : Option VS} (ha : bok a) (hb : bok b) (h : oeq a b = true) : a = b := by
  cases a <;> cases b <;> simp [oeq] at h ⊢
  rename_i x y
  exact vs_eq (show VOK x from ha).2.2.2 (show VOK y from hb).2.2.2 h

theorem oeq_refl (a : Option VS) : oeq a a = true := by
  cases a <;> simp [oeq, vc_refl]

/-- `normalize(range) == range` holds exactly for the canonical ranges. -/
theorem canon_ceq (r : RM) (hr : r.ok) : ceq (normR r) (.range r) = true ↔ CanonR r := by
  constructor
  · intro h
    cases hn : normR r with
    | range x =>
      rw [hn] at h
      obtain ⟨cx, xk⟩ := canon_normR r hr x hn
      simp only [ceq, req, Bool.and_eq_true, beq_iff_eq] at h
      obtain ⟨⟨⟨e1, e2⟩, e3⟩, e4⟩ := h
      have := vs_of_oeq xk.1 hr.1 e1
      have := vs_of_oeq xk.2 hr.2 e2
      obtain ⟨cl, ch, cc⟩ := cx
      refine ⟨?_, ?_, ?_⟩
      · rw [← e3, ← ‹x.lo = r.lo›]; exact cl
      · rw [← e4, ← ‹x.hi = r.hi›]; exact ch
      · rw [← e3, ← e4, ← ‹x.lo = r.lo›, ← ‹x.hi = r.hi›]; exact cc
    | any => exact absurd hn (normR_ne_any r)
    | _ => rw [hn] at h; simp [ceq] at h
  · intro h
    obtain ⟨alt, e⟩ := normR_canon r h
    rw [e]
    simp [ceq, req, oeq_refl]

open Elixir.HexSolver.Constraints in
theorem canonical_code (D : Dispatcher) (t : Term) (l : RM) (hl : «range/1» t = .ok l.term) (lk : l.ok) :
    «canonical?/1» D t = .ok (boolT (ceq (normR l) (.range l))) := by
  simp only [«canonical?/1», hl, bind, Except.bind, normalize_code D l lk.1 lk.2]
  exact ceq_code (normR l) (.range l)

/-- A missing bound is exclusive. -/
def canonR (l : RM) : Bool := (l.lo.isSome || !l.il) && (l.hi.isSome || !l.ih)

theorem canonR_of (r : RM) (h : CanonR r) : canonR r = true := by
  obtain ⟨hl, hh, -⟩ := h
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  simp only at hl hh
  simp only [canonR, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · cases lo with
    | some => exact .inl rfl
    | none => simp [normLo] at hl; exact .inr hl
  · cases hi with
    | some => exact .inl rfl
    | none => simp [normHi] at hh; exact .inr hh

theorem range_canon {D : Dispatcher} {r : Term} (h : «range?/1» r = .ok Term.true)
    (hc : «canonical?/1» D r = .ok Term.true) :
    ∃ l : RM, «range/1» r = .ok l.term ∧ validR l = true ∧ l.ok ∧ l.alt = false ∧ CanonR l := by
  obtain ⟨l, hl, lv, lk, la⟩ := range_rm h
  rw [canonical_code D r l hl lk] at hc
  simp only [Except.ok.injEq, Term.«true», boolT_true_iff] at hc
  exact ⟨l, hl, lv, lk, la, (canon_ceq l lk).mp hc⟩

set_option hygiene false in
/-- `hs_rank` for the goal and every hypothesis. -/
macro "hs_rank_all" : tactic => `(tactic| (
  try simp only [okeys, List.nil_append, List.cons_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.singleton_append] at hf
  try simp only [vc, hf, true_or, or_true, Int.compare_eq_lt, Int.compare_eq_gt, Int.compare_eq_eq] at *
  clear hf
  hs_ranks f))

theorem valid_cross (l r : RM) (x : Bool) (h : slower r l = false) :
    validR ⟨l.lo, r.hi, l.il, r.ih, x⟩ = true := by
  obtain ⟨lo, hi, il, ih, a1⟩ := l
  obtain ⟨lo', hi', il', ih', a2⟩ := r
  simp only [slower] at h
  simp only [validR]
  cases lo <;> cases hi' <;> try rfl
  rename_i m h'
  simp only at h ⊢
  rw [vc_swap] at h
  cases e : vc m h' <;> simp only [e, Ordering.swap] at h ⊢ <;> try rfl
  · simp only [Bool.or_eq_false_iff, Bool.not_eq_false'] at h; simp [h.1, h.2]
  · cases h

theorem valid_alt (r : RM) (x : Bool) : validR ⟨r.lo, r.hi, r.il, r.ih, x⟩ = validR r := rfl

theorem merged_valid (l r : RM) (lv : validR l = true) (rv : validR r = true) (s1 : slower l r = false)
    (s2 : slower r l = false) :
    validR ⟨if alower l r then r.lo else l.lo, if ahigher l r then r.hi else l.hi,
      if alower l r then r.il else l.il, if ahigher l r then r.ih else l.ih, false⟩ = true := by
  cases alower l r <;> cases ahigher l r <;> simp only [ite_true, ite_false, Bool.false_eq_true]
  · rw [valid_alt]; exact lv
  · exact valid_cross l r false s2
  · exact valid_cross r l false s1
  · rw [valid_alt]; exact rv

/-- The bounds of a canonical range stay canonical when taken into the
intersection of two ranges. -/
theorem merged_canon (l r : RM) (lc : CanonR l) (rc : CanonR r) :
    normLo (if alower l r then r.lo else l.lo) (if alower l r then r.il else l.il) =
      (if alower l r then r.lo else l.lo, if alower l r then r.il else l.il) ∧
    normHi (if ahigher l r then r.hi else l.hi) (if ahigher l r then r.ih else l.ih) =
      some (if ahigher l r then r.hi else l.hi, if ahigher l r then r.ih else l.ih) := by
  constructor
  · split
    · exact rc.1
    · exact lc.1
  · split
    · exact rc.2.1
    · exact lc.2.1

theorem collapse_valid (mn mx : Option VS) (imn imx : Bool) (h : validR ⟨mn, mx, imn, imx, false⟩ = true) :
    collapseM mn mx imn imx ≠ .empty := by
  unfold collapseM
  split
  · split <;> simp
  · simp
  · rename_i a b _ _
    simp only [validR] at h
    split
    · rename_i e; rw [e] at h; simp at h
    · rename_i e; rw [e] at h
      simp only at h
      rw [h]; simp
    · split
      · simp
      · split
        · simp
        · split <;> simp
  · simp

theorem intersect_empty (l r : RM) (lv : validR l = true) (rv : validR r = true) (lc : CanonR l) (rc : CanonR r)
    (c : CM) (h : intersectR l r = some c) : c.isEmpty = (slower l r || slower r l) := by
  unfold intersectR at h
  by_cases hs : (slower l r || slower r l) = true
  · simp only [hs, ite_true, Option.some.injEq] at h
    subst h; exact hs.symm
  · simp only [hs, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    have s1 : slower l r = false := by cases h : slower l r <;> simp_all
    have s2 : slower r l = false := by cases h : slower r l <;> simp_all
    rw [s1, s2]
    subst h
    have mv := merged_valid l r lv rv s1 s2
    obtain ⟨ml, mh⟩ := merged_canon l r lc rc
    unfold normR
    simp only [ml, mh]
    have := collapse_valid _ _ _ _ mv
    revert this
    cases collapseM _ _ _ _ <;> simp [CM.isEmpty]

open Elixir.HexSolver.Constraints in
theorem allows_any_intersect (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_intersect:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_intersect:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_any_intersect:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, cl⟩, cr⟩ := requires
  obtain ⟨l, hl, lv, lk, -, lc⟩ := range_canon hl cl
  obtain ⟨r, hr, rv, rk, -, rc⟩ := range_canon hr cr
  obtain ⟨c, hc, -⟩ := intersect_model l r minV minV_ok lk rk
  have he := intersect_empty l r lv rv lc rc c hc
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «allows_any_intersect:ensures/2», hl, hr, bind, Except.bind, allows_any_code,
    intersect_code _ _ (ofTable_inner _ n) l r c lk rk hc]
  revert he
  cases c <;> cases slower l r <;> cases slower r l <;> intro he <;> simp only [CM.isEmpty] at he <;> hs_maps <;>
    simp [Erlang.erlang.«==/2»] at he ⊢

theorem low_sub (l r : RM) (v : VS) (h : alower r l = false) (hv : lowOK r.lo r.il v = true) :
    lowOK l.lo l.il v = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ [v.key])
  revert h hv
  cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    (try simp only [alower, lowOK]) <;> hs_rank <;> intro h hv <;> hs_omega

theorem high_sub (l r : RM) (v : VS) (h : ahigher r l = false) (hv : highOK r.hi r.ih v = true) :
    highOK l.hi l.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  revert h hv
  cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro h hv <;> hs_omega

open Elixir.HexSolver.Constraints in
theorem allows_all_sound (left right version : Term)
    (requires : «allows_all_sound:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_sound:ensures/3» Erlang.program.fun_table depth left right version = .ok Term.true := by
  simp only [«allows_all_sound:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨l, hl, -⟩ := range_rm hl
  obtain ⟨r, hr, -⟩ := range_rm hr
  obtain ⟨w, hw, -⟩ := version_vs hv
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «allows_all_sound:ensures/3», hl, hr, hw, bind, Except.bind,
    allows_all_code _ _ (ofTable_inner _ n), allows_code, andAlso_ok_boolT]
  cases ha : alower r l <;> cases hh : ahigher r l <;> cases hrv : allowsR r w <;>
    simp only [Bool.not_false, Bool.not_true, Bool.and_true, Bool.and_false] <;>
    try rfl
  simp only [allowsR, Bool.and_eq_true] at hrv
  have := low_sub l r w ha hrv.1
  have := high_sub l r w hh hrv.2
  simp [allowsR, *]

theorem sub_hi (l r : RM) (rv : validR r = true) (h : ahigher r l = false) : slower l r = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ okeys hi')
  revert rv h
  cases hi <;> cases lo' <;> cases hi' <;> cases ih <;> cases il' <;> cases ih' <;>
    (try simp only [validR, ahigher, slower]) <;> hs_rank <;> intro rv h <;> hs_omega

theorem sub_lo (l r : RM) (rv : validR r = true) (h : alower r l = false) : slower r l = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ okeys hi')
  revert rv h
  cases lo <;> cases lo' <;> cases hi' <;> cases il <;> cases il' <;> cases ih' <;>
    (try simp only [validR, alower, slower]) <;> hs_rank <;> intro rv h <;> hs_omega

theorem oeq_ite (c : Prop) [Decidable c] (x y z : Option VS) :
    oeq (if c then x else y) z = if c then oeq x z else oeq y z := by
  split <;> rfl

theorem beq_ite (c : Prop) [Decidable c] (x y z : Bool) :
    ((if c then x else y) == z) = if c then x == z else y == z := by
  split <;> rfl

theorem low_eq (l r : RM) (lc : canonR l = true) (rc : canonR r = true) :
    (oeq (if alower l r then r.lo else l.lo) r.lo && ((if alower l r then r.il else l.il) == r.il)) =
      !alower r l := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo')
  simp only [oeq_ite, beq_ite]
  revert lc rc
  cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    simp only [canonR, alower] <;> intro lc rc <;> (repeat' split) <;> simp only [oeq] at * <;>
    hs_rank_all <;> hs_omega

theorem high_eq (l r : RM) (lc : canonR l = true) (rc : canonR r = true) :
    (oeq (if ahigher l r then r.hi else l.hi) r.hi && ((if ahigher l r then r.ih else l.ih) == r.ih)) =
      !ahigher r l := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi')
  simp only [oeq_ite, beq_ite]
  revert lc rc
  cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    simp only [canonR, ahigher] <;> intro lc rc <;> (repeat' split) <;> simp only [oeq] at * <;>
    hs_rank_all <;> hs_omega

theorem all_model (l r : RM) (rv : validR r = true) (lc : CanonR l) (rc : CanonR r)
    (lk : l.ok) (rk : r.ok) :
    ∃ c, intersectR l r = some c ∧ ceq c (normR r) = (!alower r l && !ahigher r l) := by
  obtain ⟨c, hc, -⟩ := intersect_model l r minV minV_ok lk rk
  refine ⟨c, hc, ?_⟩
  obtain ⟨ralt, hnr⟩ := normR_canon r rc
  rw [hnr]
  unfold intersectR at hc
  by_cases hs : (slower l r || slower r l) = true
  · simp only [hs, ite_true, Option.some.injEq] at hc
    subst hc
    have ne : ceq .empty (.range ⟨r.lo, r.hi, r.il, r.ih, ralt⟩) = false := rfl
    rw [ne]
    cases ha : alower r l <;> cases hh : ahigher r l <;> try rfl
    have := sub_hi l r rv hh
    have := sub_lo l r rv ha
    simp_all
  · simp only [hs, Bool.false_eq_true, ite_false, Option.some.injEq] at hc
    have s1 : slower l r = false := by cases h : slower l r <;> simp_all
    have s2 : slower r l = false := by cases h : slower r l <;> simp_all
    subst hc
    have lo := low_eq l r (canonR_of l lc) (canonR_of r rc)
    have hi := high_eq l r (canonR_of l lc) (canonR_of r rc)
    obtain ⟨ml, mh⟩ := merged_canon l r lc rc
    unfold normR
    simp only [ml, mh]
    cases e : collapseM (if alower l r = true then r.lo else l.lo) (if ahigher l r = true then r.hi else l.hi)
        (if alower l r = true then r.il else l.il) (if ahigher l r = true then r.ih else l.ih) with
    | range x =>
      obtain ⟨e1, e2, e3, e4⟩ := collapse_range e
      simp only [ceq, req]
      rw [e1, e2, e3, e4, ← lo, ← hi]
      ac_rfl
    | any => exact absurd e (collapse_ne_any _ _ _ _)
    | _ =>
      simp only [ceq]
      rw [← lo, ← hi]
      have b1 : bok (if alower l r = true then r.lo else l.lo) := by split <;> first | exact rk.1 | exact lk.1
      have b2 : bok (if ahigher l r = true then r.hi else l.hi) := by split <;> first | exact rk.2 | exact lk.2
      symm
      rw [Bool.eq_false_iff]
      intro hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩ := hx
      rw [vs_of_oeq b1 rk.1 h1, vs_of_oeq b2 rk.2 h3, h2, h4] at e
      have := rc.2.2
      rw [e] at this
      cases this

open Elixir.HexSolver.Constraints in
theorem allows_all_intersect (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_intersect:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_intersect:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_all_intersect:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, cl⟩, cr⟩ := requires
  obtain ⟨l, hl, lv, lk, -, lc⟩ := range_canon hl cl
  obtain ⟨r, hr, rv, rk, -, rc⟩ := range_canon hr cr
  obtain ⟨c, hc, he⟩ := all_model l r rv lc rc lk rk
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «allows_all_intersect:ensures/2», hl, hr, bind, Except.bind,
    allows_all_code _ _ (ofTable_inner _ n), intersect_code _ _ (ofTable_inner _ n) l r c lk rk hc,
    normalize_code _ r rk.1 rk.2, ceq_code, he, boolT_eq_boolT, beq_self_eq_true]
  rfl

end HexSolverLaws
