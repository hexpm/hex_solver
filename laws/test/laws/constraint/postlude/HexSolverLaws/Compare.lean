module

public import HexSolverLaws.AnyAll

@[expose] public section

open Lynx

/-!
Laws about `HexSolver.Constraint.compare/2` and `Range.strictly_lower?/2`, proven
with the model in `HexSolverLaws.Range`. `compare/2` orders ranges by their lower
bound, a missing bound first and an inclusive bound before an exclusive one, which
`cmpR` models. The clauses that take a version are related to the clauses on two
ranges through `pointR`, the range of that single version.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- The model of `compare/2` on two ranges. -/
def cmpR (l r : RM) : Ordering :=
  match l.lo, r.lo with
  | none, none => .eq
  | none, some _ => .lt
  | some _, none => .gt
  | some a, some b => match vc a b with
    | .lt => .lt
    | .gt => .gt
    | .eq => if l.il == r.il then .eq else if l.il then .lt else .gt

theorem exact_boolT_true (x : Bool) : Erlang.erlang.«=:=/2» (boolT x) (.atom "true") = .ok (boolT x) := by
  cases x <;> simp [Erlang.erlang.«=:=/2»]

open Elixir.HexSolver in
theorem compare_code (l r : RM) : Constraint.«compare/2» l.term r.term = .ok (ordAtom (cmpR l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  rw [Constraint.«compare/2».eq_def]
  hs_maps
  cases lo <;> cases lo' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    simp only [boolT_eq_boolT, exact_boolT_true, guard_ok_boolT] <;>
    (try simp only [cmpR, vc, VS.key]) <;> hs_ord

theorem cmpR_swap (l r : RM) : cmpR l r = (cmpR r l).swap := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  cases lo <;> cases lo' <;> simp only [cmpR] <;> try rfl
  rename_i a b
  have s : vc a b = (vc b a).swap := tcmp_swap _ _
  rw [s]
  cases vc b a <;> cases il <;> cases il' <;> rfl

theorem vc_facts (a b c : VS) :
    (vc a b = .eq → vc a c = vc b c) ∧ (vc b c = .eq → vc a c = vc a b) ∧
      (vc a b = .lt → vc b c = .lt → vc a c = .lt) := by
  hs_keys [a.key, b.key, c.key]
  hs_rank
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl; rfl
  · rintro rfl; rfl
  · intro h1 h2
    omega

theorem cmpR_trans (a b c : RM) (h1 : cmpR a b ≠ .gt) (h2 : cmpR b c ≠ .gt) :
    cmpR a c = if cmpR a b = .eq then cmpR b c else .lt := by
  obtain ⟨lo, hi, il, ih⟩ := a
  obtain ⟨lo', hi', il', ih'⟩ := b
  obtain ⟨lo'', hi'', il'', ih''⟩ := c
  cases lo <;> cases lo' <;> cases lo'' <;> simp only [cmpR] at h1 h2 ⊢ <;> try (simp_all; done)
  rename_i x y z
  obtain ⟨f1, f2, f3⟩ := vc_facts x y z
  generalize vc x y = o1 at *
  generalize vc y z = o2 at *
  generalize vc x z = o3 at *
  cases o1 <;> cases o2 <;> simp only [reduceCtorEq, forall_const] at f1 f2 f3 <;>
    (try subst o3) <;> cases il <;> cases il' <;> cases il'' <;> simp_all

theorem slower_sound (l r : RM) (v w : VS) (h : slower l r = true) (hv : highOK l.hi l.ih v = true)
    (hw : lowOK r.lo r.il w = true) : vc v w = .lt := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ [v.key, w.key])
  revert h hv hw
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;>
    (try simp only [slower, highOK, lowOK]) <;> hs_rank <;> intro h hv hw <;> hs_omega

theorem opposite_code (o : Ordering) : «opposite/1» (ordAtom o) = .ok (ordAtom o.swap) := by
  cases o <;> rfl

theorem ordAtom_eq_ordAtom (a b : Ordering) :
    Erlang.erlang.«==/2» (ordAtom a) (ordAtom b) = .ok (boolT (a == b)) := by
  cases a <;> cases b <;> simp [ordAtom, Erlang.erlang.«==/2»]

theorem ordAtom_ne_gt (o : Ordering) :
    Erlang.erlang.«/=/2» (ordAtom o) (.atom "gt") = .ok (boolT (o != .gt)) := by
  cases o <;> rfl

open Elixir.HexSolver.Constraints in
theorem compare_swap (left right : Term)
    (requires : «compare_swap:requires/2» left right = .ok Term.true) :
    «compare_swap:ensures/2» left right = .ok Term.true := by
  simp only [«compare_swap:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨l, hl, -⟩ := range_rm hl
  obtain ⟨r, hr, -⟩ := range_rm hr
  simp only [«compare_swap:ensures/2», hl, hr, bind, Except.bind, compare_code, opposite_code,
    ordAtom_eq_ordAtom, ← cmpR_swap, beq_self_eq_true]
  rfl

open Elixir.HexSolver.Constraints in
theorem compare_trans (first second third : Term)
    (requires : «compare_trans:requires/3» first second third = .ok Term.true) :
    «compare_trans:ensures/3» first second third = .ok Term.true := by
  simp only [«compare_trans:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨ha, hb⟩, hc⟩ := requires
  obtain ⟨a, ha, -⟩ := range_rm ha
  obtain ⟨b, hb, -⟩ := range_rm hb
  obtain ⟨c, hc, -⟩ := range_rm hc
  have t := cmpR_trans a b c
  simp only [«compare_trans:ensures/3», ha, hb, hc, bind, Except.bind, compare_code, ordAtom_ne_gt,
    ordAtom_eq_eq, andAlso_ok_boolT]
  revert t
  generalize cmpR a b = x
  generalize cmpR b c = y
  generalize cmpR a c = z
  intro t
  cases x <;> cases y <;> cases z <;> simp at t <;> first | rfl | simp [ordAtom, Erlang.erlang.«==/2»]

open Elixir.HexSolver.Constraints in
theorem strictly_lower_sound (left right low high : Term)
    (requires : «strictly_lower_sound:requires/4» left right low high = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «strictly_lower_sound:ensures/4» Erlang.program.fun_table depth left right low high = .ok Term.true := by
  simp only [«strictly_lower_sound:requires/4», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, hv⟩, hw⟩ := requires
  obtain ⟨l, hl, -⟩ := range_rm hl
  obtain ⟨r, hr, -⟩ := range_rm hr
  obtain ⟨v, hv⟩ := version_vs hv
  obtain ⟨w, hw⟩ := version_vs hw
  have sound := slower_sound l r v w
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «strictly_lower_sound:ensures/4», hl, hr, hv, hw, bind, Except.bind, slower_code,
    allows_code, andAlso_ok_boolT]
  obtain ⟨a, b, c, p⟩ := v
  obtain ⟨a', b', c', p'⟩ := w
  simp only [VS.term, version_compare]
  simp only [allowsR]
  revert sound
  simp only [vc, VS.key]
  cases slower l r <;> cases lowOK l.lo l.il (a, b, c, p) <;> cases highOK l.hi l.ih (a, b, c, p) <;>
    cases lowOK r.lo r.il (a', b', c', p') <;> cases highOK r.hi r.ih (a', b', c', p') <;>
    intro sound <;> simp_all

open Elixir.HexSolver.Constraints in
theorem allows_any_symmetric (left right : Term)
    (requires : «allows_any_symmetric:requires/2» left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_symmetric:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  simp only [«allows_any_symmetric:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨l, hl, -⟩ := range_rm hl
  obtain ⟨r, hr, -⟩ := range_rm hr
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «allows_any_symmetric:ensures/2», hl, hr, bind, Except.bind, allows_any_code, boolT_eq_boolT,
    Bool.and_comm (!slower r l), beq_self_eq_true]
  rfl

/-- The range of a pointR version. -/
def pointR (v : VS) : RM := ⟨some v, some v, true, true, false⟩

theorem point_rm {t : Term} (h : «version?/1» t = .ok Term.true) :
    ∃ v : VS, «version/1» t = .ok v.term ∧
      «range/1» (.tuple #[t, t, .atom "true", .atom "true"]) = .ok (pointR v).term := by
  obtain ⟨a, b, c, p, rfl⟩ := version_spec h
  exact ⟨(a, b, c, p), rfl, rfl⟩

/-- The model of `compare/2` on a range and a version. -/
def cmpV (r : RM) (v : VS) : Ordering :=
  match r.lo with
  | none => .lt
  | some a => match vc a v with
    | .lt => .lt
    | .gt => .gt
    | .eq => if r.il then .eq else .gt

open Elixir.HexSolver in
theorem compare_version_code (r : RM) (v : VS) :
    Constraint.«compare/2» r.term v.term = .ok (ordAtom (cmpV r v)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  rw [Constraint.«compare/2».eq_def]
  hs_maps
  cases lo <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    simp only [exact_boolT_true, guard_ok_boolT] <;>
    (try simp only [cmpV, vc, VS.key]) <;> hs_ord

theorem cmpV_single (r : RM) (v : VS) : cmpV r v = cmpR r (pointR v) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases lo <;> simp only [cmpV, cmpR, pointR] <;> try rfl
  rename_i a
  cases vc a v <;> cases il <;> rfl

/-- The model of `strictly_lower?/2` on a range and a version. -/
def slowerRV (r : RM) (v : VS) : Bool :=
  match r.hi with
  | none => false
  | some h => vc h v == .lt

/-- The model of `strictly_lower?/2` on a version and a range. -/
def slowerVR (v : VS) (r : RM) : Bool :=
  match r.lo with
  | none => false
  | some m => vc v m == .lt

open Elixir.HexSolver.Constraints in
theorem slowerRV_code (r : RM) (v : VS) :
    Range.«strictly_lower?/2» r.term v.term = .ok (boolT (slowerRV r v)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  simp only [Range.«strictly_lower?/2»]
  hs_maps
  cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [slowerRV, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver.Constraints in
theorem slowerVR_code (v : VS) (r : RM) :
    Range.«strictly_lower?/2» v.term r.term = .ok (boolT (slowerVR v r)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  simp only [Range.«strictly_lower?/2»]
  hs_maps
  cases lo <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [slowerVR, vc, VS.key]) <;> hs_ord

theorem slowerRV_single (r : RM) (v : VS) (h : slowerRV r v = true) : slower r (pointR v) = true := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases hi <;> simp only [slowerRV, slower, pointR, beq_iff_eq] at h ⊢
  · exact absurd h Bool.false_ne_true
  · rw [h]

theorem slowerVR_single (v : VS) (r : RM) (h : slowerVR v r = true) : slower (pointR v) r = true := by
  obtain ⟨lo, hi, il, ih⟩ := r
  cases lo <;> simp only [slowerVR, slower, pointR, beq_iff_eq] at h ⊢
  · exact absurd h Bool.false_ne_true
  · rw [h]

open Elixir.HexSolver.Constraints in
theorem compare_range_version (left right : Term)
    (requires : «compare_range_version:requires/2» left right = .ok Term.true) :
    «compare_range_version:ensures/2» left right = .ok Term.true := by
  simp only [«compare_range_version:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨l, hl, -⟩ := range_rm hl
  obtain ⟨v, hv, hs⟩ := point_rm hr
  simp only [«compare_range_version:ensures/2», hl, hv, hs, bind, Except.bind, compare_code,
    compare_version_code, ordAtom_eq_ordAtom, cmpV_single, beq_self_eq_true]
  rfl

open Elixir.HexSolver.Constraints in
theorem strictly_lower_range_version (left right : Term)
    (requires : «strictly_lower_range_version:requires/2» left right = .ok Term.true) :
    «strictly_lower_range_version:ensures/2» left right = .ok Term.true := by
  simp only [«strictly_lower_range_version:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨l, hl, -⟩ := range_rm hl
  obtain ⟨v, hv, hs⟩ := point_rm hr
  have imp := slowerRV_single l v
  simp only [«strictly_lower_range_version:ensures/2», hl, hv, hs, bind, Except.bind, slowerRV_code,
    slower_code]
  revert imp
  cases slowerRV l v <;> intro imp
  · rfl
  · simp only [imp rfl]
    rfl

open Elixir.HexSolver.Constraints in
theorem strictly_lower_version_range (left right : Term)
    (requires : «strictly_lower_version_range:requires/2» left right = .ok Term.true) :
    «strictly_lower_version_range:ensures/2» left right = .ok Term.true := by
  simp only [«strictly_lower_version_range:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨v, hv, hs⟩ := point_rm hl
  obtain ⟨r, hr, -⟩ := range_rm hr
  have imp := slowerVR_single v r
  simp only [«strictly_lower_version_range:ensures/2», hv, hr, hs, bind, Except.bind, slowerVR_code,
    slower_code]
  revert imp
  cases slowerVR v r <;> intro imp
  · rfl
  · simp only [imp rfl]
    rfl

end HexSolverLaws
