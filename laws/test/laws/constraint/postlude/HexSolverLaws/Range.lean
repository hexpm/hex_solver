module

public import Lynx
public import HexSolverLaws.Embed
public import HexSolverLaws.Versions
public import HexSolverLaws.Next
public import Elixir.HexSolver.ConstraintLawsTest
public import Elixir.HexSolver.Constraints.Range
public import Elixir.HexSolver.Constraint
public import Erlang.program

@[expose] public section

open Lynx

/-!
A model of the `HexSolver.Constraint` functions on ranges, and of the interval
helpers of `HexSolver.Constraints.Range`, over versions ranked by `vc`. Each
`*_code` lemma shows a translated function computes its model, and the model
lemmas prove the laws by ranking the versions involved with integers.

The `HexSolver.Constraint` functions that may call function values take a
dispatcher. On ranges and versions they call none, so their `*_code` lemmas hold
for any dispatcher; the ones Lean cannot show terminate only need it to have a
level of call depth left. The laws are proven at every depth from 1.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

theorem version_spec {v : Term} (h : «version?/1» v = .ok Term.true) :
    ∃ a b c p, v = .tuple #[.integer a, .integer b, .integer c, p] := by
  rw [«version?/1».eq_def] at h
  split at h
  · rename_i a b c p
    simp only [Term.«true», Except.andAlso_eq_true, «non_neg_integer?/1»] at h
    obtain ⟨⟨⟨⟨ha, _⟩, ⟨hb, _⟩⟩, ⟨hc, _⟩⟩, _⟩ := h
    cases a <;> simp [Erlang.erlang.«is_integer/1»] at ha
    cases b <;> simp [Erlang.erlang.«is_integer/1»] at hb
    cases c <;> simp [Erlang.erlang.«is_integer/1»] at hc
    exact ⟨_, _, _, p, rfl⟩
  · simp at h

theorem bool_spec {v : Term} (h : Erlang.erlang.«is_boolean/1» v = .ok Term.true) :
    v = .atom "true" ∨ v = .atom "false" := by
  unfold Erlang.erlang.«is_boolean/1» at h
  cases v <;> simp at h
  rename_i s
  by_cases t : s = "true" <;> by_cases f : s = "false" <;> simp_all

theorem range_spec {r : Term} (h : «range?/1» r = .ok Term.true) :
    ∃ mn mx im iM, r = .tuple #[mn, mx, im, iM] ∧ «bound?/1» mn = .ok Term.true ∧
      «bound?/1» mx = .ok Term.true ∧ (im = .atom "true" ∨ im = .atom "false") ∧
      (iM = .atom "true" ∨ iM = .atom "false") ∧
      («range/1» r >>= Elixir.HexSolver.Constraints.Range.«valid?/1») = .ok Term.true := by
  rw [«range?/1».eq_def] at h
  split at h
  · rename_i mn mx im iM
    simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨⟨hn, hx⟩, hi⟩, hI⟩, hv⟩ := h
    exact ⟨mn, mx, im, iM, rfl, hn, hx, bool_spec hi, bool_spec hI, hv⟩
  · simp at h


/-- A dispatcher of a program's table one level down from depth `n + 1`. -/
theorem ofTable_inner (table : Term.FunTable) (n : Nat) :
    (Dispatcher.ofTable table (n + 1)).inner = some (Dispatcher.ofTable table n) := rfl

/-- A law holds from depth 1 when it holds at every depth `n + 1`. -/
theorem from_depth_one {P : Nat → Prop} (h : ∀ n, P (n + 1)) : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth → P depth :=
  ⟨1, fun depth hd => by obtain ⟨n, rfl⟩ : ∃ n, depth = n + 1 := ⟨depth - 1, by omega⟩; exact h n⟩

/-- A requirement stated from some depth holds at that depth. -/
theorem at_bound {P : Nat → Prop} (h : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth → P depth) : ∃ n, P n := by
  obtain ⟨bound, h⟩ := h
  exact ⟨bound, h bound (Nat.le_refl _)⟩

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem allows_code (D : Dispatcher) (r : RM) (v : VS) :
    Constraint.«allows?/2» D r.term v.term = .ok (boolT (allowsR r v)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a, b, c, p⟩ := v
  simp only [Constraint.«allows?/2», Range.«version_compare/2»]
  hs_maps
  cases lo <;> cases hi <;> (try simp only [bterm, VS.term]) <;> (try hs_vers) <;>
    simp only [ordAtom_eq_lt, ordAtom_eq_eq, atom_eq_atom, String.reduceBEq, andAlso_ok_boolT,
      orElse_ok_boolT, guard_boolT, orElse_true, andAlso_false, guard_true, allowsR, lowOK, highOK, vc,
      VS.key] <;>
    (repeat' split) <;> simp_all

def validR (r : RM) : Bool :=
  match r.lo, r.hi with
  | some l, some h => match vc l h with
    | .lt => true
    | .eq => r.il && r.ih
    | .gt => false
  | _, _ => true

def slower (l r : RM) : Bool :=
  match l.hi, r.lo with
  | some h, some m => match vc h m with
    | .lt => true
    | .eq => !l.ih || !r.il
    | .gt => false
  | _, _ => false

def alower (l r : RM) : Bool :=
  match l.lo, r.lo with
  | none, some _ => true
  | none, none => false
  | some _, none => false
  | some a, some b => match vc a b with
    | .lt => true
    | .eq => l.il && !r.il
    | .gt => false

def ahigher (l r : RM) : Bool :=
  match l.hi, r.hi with
  | none, some _ => true
  | none, none => false
  | some _, none => false
  | some a, some b => match vc a b with
    | .lt => false
    | .eq => l.ih && !r.ih
    | .gt => true

macro "hs_bool" : tactic => `(tactic| try simp only [ordAtom_eq_lt, ordAtom_eq_eq, atom_eq_atom,
  String.reduceBEq, andAlso_ok_boolT, orElse_ok_boolT, guard_boolT, orElse_true, orElse_false,
  andAlso_true, andAlso_false, guard_true, guard_false, vc, VS.key] at *)

meta section

open Lean Elab Tactic in
/-- Case on the first version comparison in the goal. -/
elab "hs_gen" : tactic => withMainContext do
  let mut types := #[← instantiateMVars (← getMainTarget)]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      types := types.push (← instantiateMVars decl.type)
  let some e := types.findSome? (·.find? (·.isAppOfArity ``HexSolverLaws.tcmp 2)) | throwError "no comparison left"
  let stx ← Lean.Elab.Term.exprToSyntax e
  evalTactic (← `(tactic| generalize $stx:term = o at *))
  evalTactic (← `(tactic| cases o))

end

macro "hs_ord" : tactic => `(tactic| (repeat' hs_gen) <;> (try subst_vars) <;> (try simp_all [ordAtom]) <;>
  (repeat' split) <;> (try simp_all) <;> (try (subst_vars; rfl)))

open Elixir.HexSolver.Constraints in
theorem valid_code (r : RM) : Range.«valid?/1» r.term = .ok (boolT (validR r)) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  simp only [Range.«valid?/1», Range.«version_compare/2»]
  hs_maps
  cases lo <;> cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [validR, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver.Constraints in
theorem slower_code (l r : RM) : Range.«strictly_lower?/2» l.term r.term = .ok (boolT (slower l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Range.«strictly_lower?/2»]
  hs_maps
  cases hi <;> cases lo' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [slower, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver.Constraints in
theorem alower_code (l r : RM) : Range.«allows_lower?/2» l.term r.term = .ok (boolT (alower l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Range.«allows_lower?/2»]
  hs_maps
  cases lo <;> cases lo' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [alower, vc, VS.key]) <;> hs_ord

open Elixir.HexSolver.Constraints in
theorem ahigher_code (l r : RM) : Range.«allows_higher?/2» l.term r.term = .ok (boolT (ahigher l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Range.«allows_higher?/2»]
  hs_maps
  cases hi <;> cases hi' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [ahigher, vc, VS.key]) <;> hs_ord

/-- The model of `intersect/2` on two ranges. -/
def intersectR (l r : RM) : Option CM :=
  if slower l r || slower r l then some .empty else
  some (normR ⟨if alower l r then r.lo else l.lo, if ahigher l r then r.hi else l.hi,
    if alower l r then r.il else l.il, if ahigher l r then r.ih else l.ih, false⟩)

meta section

open Lean Elab Tactic in
/-- Case on the first model predicate application found in the goal. -/
elab "hs_genb" : tactic => withMainContext do
  let t ← instantiateMVars (← getMainTarget)
  let names := [``HexSolverLaws.slower, ``HexSolverLaws.alower, ``HexSolverLaws.ahigher, ``HexSolverLaws.allowsR, ``HexSolverLaws.validR]
  let some e := t.find? (fun e => names.any (e.isAppOfArity · 2) || e.isAppOfArity ``HexSolverLaws.validR 1)
    | throwError "no predicate left"
  let stx ← Lean.Elab.Term.exprToSyntax e
  evalTactic (← `(tactic| generalize $stx:term = b at *))
  evalTactic (← `(tactic| cases b))

end

set_option maxHeartbeats 4000000 in
open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem intersect_code (D D' : Dispatcher) (hD : D.inner = some D') (l r : RM) (c : CM) (hl : l.ok) (hr : r.ok)
    (h : intersectR l r = some c) : Constraint.«intersect/2» D l.term r.term = .ok c.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  simp only [Constraint.«intersect/2»]
  simp only [slower_code, alower_code, ahigher_code]
  simp only [intersectR] at h
  cases h1 : slower l r <;> cases h2 : slower r l <;> cases hal : alower l r <;> cases hah : ahigher l r <;>
    simp only [h1, h2, hal, hah, Bool.or_true, Bool.or_false, ite_true, ite_false, Bool.false_eq_true,
      Option.some.injEq] at h <;> subst h
  all_goals
    obtain ⟨lo, hi, il, ih, a1⟩ := l
    obtain ⟨lo', hi', il', ih', a2⟩ := r
    obtain ⟨hl1, hl2⟩ := hl
    obtain ⟨hr1, hr2⟩ := hr
    hs_maps
    hs_bool
    iterate 4 (split; · rename_i heq; simp at heq)
  all_goals
    first
      | rfl
      | exact normalize_code _ ⟨_, _, _, _, false⟩ (by assumption) (by assumption)

def okeys : Option VS → List Term
  | none => []
  | some v => [v.key]

meta section

open Lean Elab Tactic in
/-- Replace every rank `f k` in the goal and hypotheses with a fresh integer. -/
elab "hs_ranks" f:ident : tactic => withMainContext do
  let fv ← getFVarId f
  for _ in [0:12] do
    let mut types := #[← instantiateMVars (← getMainTarget)]
    for decl in ← getLCtx do
      unless decl.isImplementationDetail do
        types := types.push (← instantiateMVars decl.type)
    let some e := types.findSome? (·.find? (fun e => e.isApp && e.appFn!.isFVarOf fv && !e.hasLooseBVars))
      | break
    let stx ← Lean.Elab.Term.exprToSyntax e
    evalTactic (← `(tactic| generalize $stx:term = x at *))

end

set_option hygiene false in
/-- Rank the given keys by integers. -/
macro "hs_keys" keys:term : tactic => `(tactic|
  obtain ⟨f, hf⟩ := embed tcmp tcmp_swap tcmp_trans $keys)

set_option hygiene false in
/-- Rewrite comparisons of the ranked keys to comparisons of their integer ranks. -/
macro "hs_rank" : tactic => `(tactic| (
  try simp only [okeys, List.nil_append, List.cons_append, List.mem_cons, List.mem_nil_iff, or_false,
    List.singleton_append] at hf
  try simp only [vc, hf, true_or, or_true, Int.compare_eq_lt, Int.compare_eq_gt, Int.compare_eq_eq]
  clear hf
  hs_ranks f))

meta section

open Lean Elab Tactic in
/-- Split the first `if` or `match` found in the goal or in a hypothesis. -/
elab "hs_split" : tactic => withMainContext do
  try evalTactic (← `(tactic| split)); return
  catch _ => pure ()
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      let stx := mkIdent decl.userName
      try
        evalTactic (← `(tactic| split at $stx:ident))
        return
      catch _ => pure ()
  throwError "nothing to split"

end

macro "hs_omega" : tactic => `(tactic|
  (repeat' hs_split) <;> (try simp [Int.compare_eq_lt, Int.compare_eq_gt, Int.compare_eq_eq] at *) <;> omega)

theorem low_merge (l r : RM) (v : VS) :
    lowOK (if alower l r then r.lo else l.lo) (if alower l r then r.il else l.il) v =
      (lowOK l.lo l.il v && lowOK r.lo r.il v) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys lo ++ okeys lo' ++ [v.key])
  split <;> rename_i hal <;> revert hal <;> cases lo <;> cases lo' <;> cases il <;> cases il' <;>
    (try simp only [alower, lowOK]) <;> hs_rank <;> intro hal <;> hs_omega

theorem high_merge (l r : RM) (v : VS) :
    highOK (if ahigher l r then r.hi else l.hi) (if ahigher l r then r.ih else l.ih) v =
      (highOK l.hi l.ih v && highOK r.hi r.ih v) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys hi' ++ [v.key])
  split <;> rename_i hah <;> revert hah <;> cases hi <;> cases hi' <;> cases ih <;> cases ih' <;>
    (try simp only [ahigher, highOK]) <;> hs_rank <;> intro hah <;> hs_omega

theorem disjoint (l r : RM) (v : VS) (h : slower l r = true) :
    (highOK l.hi l.ih v && lowOK r.lo r.il v) = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  hs_keys (okeys hi ++ okeys lo' ++ [v.key])
  revert h
  cases hi <;> cases lo' <;> cases ih <;> cases il' <;>
    (try simp only [slower, highOK, lowOK]) <;> hs_rank <;> intro h <;> hs_omega

theorem single (a b v : VS) (e : vc a b = .eq) :
    (lowOK (some a) true v && highOK (some b) true v) = (vc a v == .eq) := by
  hs_keys [a.key, b.key, v.key]
  revert e
  simp only [lowOK, highOK]
  hs_rank
  intro e
  hs_omega

theorem intersect_model (l r : RM) (v : VS) (hv : VOK v) (hl : l.ok) (hr : r.ok) :
    ∃ c, intersectR l r = some c ∧ allowsC c v = (allowsR l v && allowsR r v) := by
  unfold intersectR
  by_cases hs : (slower l r || slower r l) = true
  · simp only [hs, ite_true]
    refine ⟨.empty, rfl, ?_⟩
    simp only [allowsC, allowsR]
    have d : (highOK l.hi l.ih v && lowOK r.lo r.il v) = false ∨
        (highOK r.hi r.ih v && lowOK l.lo l.il v) = false := by
      rcases Bool.or_eq_true_iff.mp hs with h | h
      · exact .inl (disjoint l r v h)
      · exact .inr (disjoint r l v h)
    revert d
    cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
      cases highOK r.hi r.ih v <;> simp
  · simp only [hs, Bool.false_eq_true, ite_false]
    refine ⟨_, rfl, ?_⟩
    rw [allows_normR _ (by dsimp only; split <;> first | exact hr.1 | exact hl.1)
      (by dsimp only; split <;> first | exact hr.2 | exact hl.2) v hv]
    simp only [allowsR]
    rw [low_merge, high_merge]
    cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
      cases highOK r.hi r.ih v <;> rfl

open Elixir.HexSolver Elixir.HexSolver.Constraints in
theorem constraint_allows_code (D : Dispatcher) (c : CM) (v : VS) :
    Constraint.«allows?/2» D c.term v.term = .ok (boolT (allowsC c v)) := by
  obtain ⟨a, b, cc, p⟩ := v
  cases c with
  | empty => simp [Constraint.«allows?/2», allowsC, Term.getMapKeys]
  | ver w =>
    obtain ⟨a', b', c', p'⟩ := w
    simp [Constraint.«allows?/2», allowsC, Term.getMapKeys, version_eq, vc, VS.key]
    cases tcmp (key a' b' c' p') (key a b cc p) <;> rfl
  | range r => exact allows_code D r (a, b, cc, p)
  | any => simp [Constraint.«allows?/2», Range.«version_compare/2», allowsC, Term.getMapKeys]

theorem version_ok {v : Term} (h : «version?/1» v = .ok Term.true) :
    ∃ w : VS, v = .tuple #[.integer w.1, .integer w.2.1, .integer w.2.2.1, w.2.2.2] ∧ VOK w := by
  rw [«version?/1».eq_def] at h
  split at h
  · rename_i a b c p
    simp only [Term.«true», Except.andAlso_eq_true] at h
    obtain ⟨⟨⟨ha, hb⟩, hc⟩, hp⟩ := h
    cases a <;> simp [«non_neg_integer?/1», Erlang.erlang.«is_integer/1»] at ha
    cases b <;> simp [«non_neg_integer?/1», Erlang.erlang.«is_integer/1»] at hb
    cases c <;> simp [«non_neg_integer?/1», Erlang.erlang.«is_integer/1»] at hc
    exact ⟨(_, _, _, p), rfl, by simp only; omega, by simp only; omega, by simp only; omega, pre_ok hp⟩
  · simp at h

theorem version_vs {v : Term} (h : «version?/1» v = .ok Term.true) :
    ∃ w : VS, «version/1» v = .ok w.term ∧ VOK w := by
  obtain ⟨w, rfl, hw⟩ := version_ok h
  exact ⟨w, rfl, hw⟩

theorem bound_opt {b : Term} (h : «bound?/1» b = .ok Term.true) :
    ∃ o : Option VS, «bound/1» b = .ok (bterm o) ∧ bok o ∧ (o = none → b = .atom "nil") := by
  rw [«bound?/1».eq_def] at h
  split at h
  · exact ⟨none, rfl, trivial, fun _ => rfl⟩
  · obtain ⟨w, rfl, hw⟩ := version_ok h
    exact ⟨some w, rfl, hw, fun h => nomatch h⟩

theorem bool_opt {t : Term} (h : t = .atom "true" ∨ t = .atom "false") : ∃ x : Bool, t = boolT x := by
  rcases h with rfl | rfl
  · exact ⟨true, rfl⟩
  · exact ⟨false, rfl⟩

theorem range_rm {r : Term} (h : «range?/1» r = .ok Term.true) :
    ∃ l : RM, «range/1» r = .ok l.term ∧ validR l = true ∧ l.ok ∧ l.alt = false := by
  obtain ⟨mn, mx, im, iM, rfl, hn, hx, hi, hI, hv⟩ := range_spec h
  obtain ⟨lo, hlo, blo, -⟩ := bound_opt hn
  obtain ⟨hi', hhi, bhi, -⟩ := bound_opt hx
  obtain ⟨il, rfl⟩ := bool_opt hi
  obtain ⟨ih, rfl⟩ := bool_opt hI
  have built : «range/1» (.tuple #[mn, mx, boolT il, boolT ih]) = .ok (RM.term ⟨lo, hi', il, ih, false⟩) := by
    simp only [«range/1», hlo, hhi]
    rfl
  refine ⟨⟨lo, hi', il, ih, false⟩, built, ?_, ⟨blo, bhi⟩, rfl⟩
  rw [built] at hv
  have := valid_code ⟨lo, hi', il, ih, false⟩
  simp only [bind, Except.bind] at hv
  rw [this] at hv
  cases h : validR ⟨lo, hi', il, ih, false⟩ <;> simp_all

theorem intersect_allows (left right version : Term)
    (requires : «intersect_allows:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_allows:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  simp only [«intersect_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨l, hl, -, lk, -⟩ := range_rm hl
  obtain ⟨r, hr, -, rk, -⟩ := range_rm hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  obtain ⟨c, hc, ha⟩ := intersect_model l r w wk lk rk
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «intersect_allows:ensures/3», hl, hr, hw, bind, Except.bind,
    intersect_code _ _ (ofTable_inner _ n) l r c lk rk hc, constraint_allows_code, allows_code, andAlso_ok_boolT,
    boolT_eq_boolT, ha, beq_self_eq_true]
  rfl

end HexSolverLaws
