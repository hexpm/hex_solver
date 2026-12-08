module

public import Lynx
public import HexSolverLaws.FromList

@[expose] public section

open Lynx

/-!
A model of `HexSolver.Constraint.difference/2` on two ranges and on a range and
a version. The parts of a range below and above another range are modeled by
`beforeR` and `afterR`, which also record when the `true = ...` assertions of
`difference/2` would raise; `before_some` and `after_some` show they never do.
`Constraint.allows?/2` on a union of two parts calls itself on each part through
`Enum.any?/2`, a call of a function value that takes one level of call depth.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- Term equality `==` of two bounds. -/
def oeqB : Option VS → Option VS → Bool
  | none, none => true
  | some a, some b => vc a b == .eq
  | _, _ => false

/-- The part of `l` below `r`: `some none` when there is none, and `none` when
an assertion of `difference/2` raises. -/
def beforeR (l r : RM) : Option (Option CM) :=
  if alower l r then
    if oeqB l.lo r.lo then
      match l.lo with
      | some a => if l.il && !r.il then some (some (.ver a)) else none
      | none => none
    else some (some (.range ⟨l.lo, r.lo, l.il, !r.il, false⟩))
  else some none

/-- The part of `l` above `r`, as `beforeR`. -/
def afterR (l r : RM) : Option (Option CM) :=
  if ahigher l r then
    if oeqB l.hi r.hi then
      match l.hi with
      | some a => if l.ih && !r.ih then some (some (.ver a)) else none
      | none => none
    else some (some (.range ⟨r.hi, l.hi, !r.ih, l.ih, false⟩))
  else some none

/-- A result of `difference/2`: one constraint, or a union of two. -/
inductive DM where
  | one (c : CM)
  | two (a b : CM)

@[reducible] def DM.term : DM → Term
  | .one c => c.term
  | .two a b => .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Union"),
      (.atom "ranges", Term.list [a.term, b.term])]

/-- A result of `from_list/1` of at most two constraints. -/
def dmOf : List CM → DM
  | [] => .one .empty
  | [c] => .one c
  | a :: b :: _ => .two a b

/-- The parts below and above that `difference/2` passes to `from_list/1`. -/
def partsL (b a : Option CM) : List CM := [b, a].filterMap id

/-- `from_list/1` of the parts below and above. -/
def joinD (b a : Option CM) : DM := dmOf (fromLs (partsL b a))

theorem fromLs_length (cs : List CM) : (fromLs cs).length ≤ cs.length := by
  unfold fromLs
  exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem dmOf_term (ps : List CM) (h : ps.length ≤ 2) : (dmOf ps).term = fromT ps := by
  match ps, h with
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl

theorem joinD_term (b a : Option CM) : (joinD b a).term = fromT (fromLs (partsL b a)) := by
  apply dmOf_term
  refine Nat.le_trans (fromLs_length _) ?_
  cases b <;> cases a <;> simp [partsL]

/-- `difference/2` on two ranges, or `none` when it raises. -/
def diffR (l r : RM) : Option DM :=
  if anyR l r then
    match beforeR l r, afterR l r with
    | some b, some a => some (joinD b a)
    | _, _ => none
  else some (.one (.range l))

meta section

open Lean Elab Tactic in
/-- Case on whether the first version comparison in the goal is `.eq`. -/
elab "hs_eq" : tactic => withMainContext do
  let some e := (← instantiateMVars (← getMainTarget)).find? (·.isAppOfArity ``HexSolverLaws.tcmp 2)
    | throwError "no comparison left"
  let stx ← Lean.Elab.Term.exprToSyntax e
  evalTactic (← `(tactic| by_cases e : $stx:term = .eq <;> simp only [e, beq_self_eq_true, ite_true, ite_false,
    Bool.false_eq_true, reduceCtorEq, beq_iff_eq] at *))

end

theorem map_eq_nil (m : List (Term × Term)) : Erlang.erlang.«==/2» (.map m) (.atom "nil") = .ok Term.false := by
  simp [Erlang.erlang.«==/2»]
  try (rw [Term.compare_step]; simp [Term.Compare.compareStep])

theorem reject_nil_cons (n : Nat) (rest : Term) :
    Elixir.Enum.«reject_list/2» (DT n) (.cons (.atom "nil") rest)
        (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 1 #[]) =
      Elixir.Enum.«reject_list/2» (DT n) rest
        (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 1 #[]) := by
  rw [Elixir.Enum.«reject_list/2».eq_def]
  simp only
  rw [Erlang.program.«Elixir.HexSolver.Constraint:-difference/2-fun-0-/1».pure]
  simp [Elixir.HexSolver.Constraint.«-difference/2-fun-0-/1», Erlang.erlang.«==/2», Term.isMember]

theorem reject_map_cons (n : Nat) (m : List (Term × Term)) (rest : Term) :
    Elixir.Enum.«reject_list/2» (DT n) (.cons (.map m) rest)
        (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 1 #[]) =
      (do let t ← Elixir.Enum.«reject_list/2» (DT n) rest
            (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 1 #[])
          pure (.cons (.map m) t)) := by
  rw [Elixir.Enum.«reject_list/2».eq_def]
  simp only
  rw [Erlang.program.«Elixir.HexSolver.Constraint:-difference/2-fun-0-/1».pure]
  simp [Elixir.HexSolver.Constraint.«-difference/2-fun-0-/1», map_eq_nil, Term.isMember]

theorem reject_nil (n : Nat) :
    Elixir.Enum.«reject_list/2» (DT n) .nil
        (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 1 #[]) = .ok .nil := by
  rw [Elixir.Enum.«reject_list/2».eq_def]
  rfl

set_option maxHeartbeats 4000000 in
open Elixir.HexSolver in
theorem diff_parts_code (D D' : Dispatcher) (hD : D.inner = some D') (n : Nat) (hn : D' = DT n) (l r : RM)
    (b a : Option CM) (hb : beforeR l r = some b) (ha : afterR l r = some a) :
    Constraint.«difference/2» D l.term r.term =
      if anyR l r then Constraint.«from_list/1» D' (Term.list ((partsL b a).map CM.term)) else .ok l.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD hn
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [Constraint.«difference/2»]
  hs_maps
  simp only [any_code, alower_code, ahigher_code]
  hs_bool
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  simp only [beforeR, afterR] at hb ha
  revert hb ha
  cases anyR ⟨lo, hi, il, ih, _⟩ ⟨lo', hi', il', ih', _⟩
  · simp
  cases alower ⟨lo, hi, il, ih, _⟩ ⟨lo', hi', il', ih', _⟩ <;> cases ahigher ⟨lo, hi, il, ih, _⟩ ⟨lo', hi', il', ih', _⟩ <;>
    simp only [Bool.false_eq_true, ite_true, ite_false] <;> intro hb ha
  all_goals (cases lo <;> cases lo' <;> cases hi <;> cases hi' <;> (try simp only [bterm, VS.term]) <;>
    (try hs_vers) <;> (try hs_bool) <;> (try simp only [Term.«true», Term.«false», oeqB] at hb ha ⊢) <;>
    (try hs_bool))
  all_goals (try simp only [not_boolT, Bool.false_eq_true, ite_true, ite_false, andAlso_ok_boolT] at hb ha ⊢)
  all_goals (repeat' hs_eq)
  all_goals (cases il <;> cases ih <;> cases il' <;> cases ih' <;>
    simp [Elixir.Enum.«reject/2», reject_nil_cons, reject_map_cons, reject_nil, partsL] at hb ha ⊢ <;> (try subst hb) <;> (try subst ha) <;> (try rfl))

/-- Membership in a part that may be missing. -/
def optC : Option CM → VS → Bool
  | none, _ => false
  | some c, v => allowsC c v

def allowsD (d : DM) (v : VS) : Bool :=
  match d with
  | .one c => allowsC c v
  | .two a b => allowsC a v || allowsC b v

theorem allowsD_dmOf (ps : List CM) (h : ps.length ≤ 2) (v : VS) : allowsD (dmOf ps) v = anyC ps v := by
  match ps, h with
  | [], _ => rfl
  | [_], _ => simp [dmOf, allowsD, anyC]
  | [_, _], _ => simp [dmOf, allowsD, anyC]

/-- The parts are constraints `from_list/1` normalizes. -/
def PartsOK (b a : Option CM) : Prop := ∀ c ∈ partsL b a, AccOK c

theorem join_allows (b a : Option CM) (ok : PartsOK b a) (v : VS) (hv : VOK v) :
    allowsD (joinD b a) v = (optC b v || optC a v) := by
  rw [joinD, allowsD_dmOf _ (Nat.le_trans (fromLs_length _) (by cases b <;> cases a <;> simp [partsL])),
    anyC_fromLs _ ok v hv]
  cases b <;> cases a <;> simp [partsL, anyC, optC]

theorem high_flip (b v : VS) (i : Bool) : highOK (some b) (!i) v = !lowOK (some b) i v := by
  hs_keys [b.key, v.key]
  cases i <;> simp only [highOK, lowOK] <;> hs_rank <;> hs_omega

theorem low_flip (b v : VS) (i : Bool) : lowOK (some b) (!i) v = !highOK (some b) i v := by
  hs_keys [b.key, v.key]
  cases i <;> simp only [highOK, lowOK] <;> hs_rank <;> hs_omega

theorem point_low (a b v : VS) (e : vc a b = .eq) :
    (vc a v == .eq) = (lowOK (some a) true v && !lowOK (some b) false v) := by
  hs_keys [a.key, b.key, v.key]
  revert e
  simp only [lowOK]
  hs_rank
  intro e
  hs_omega

theorem point_high (a b v : VS) (e : vc a b = .eq) :
    (vc a v == .eq) = (highOK (some a) true v && !highOK (some b) false v) := by
  hs_keys [a.key, b.key, v.key]
  revert e
  simp only [highOK]
  hs_rank
  intro e
  hs_omega

theorem before_allows (l r : RM) (v : VS) (b : Option CM) (h : beforeR l r = some b) :
    optC b v = (lowOK l.lo l.il v && !lowOK r.lo r.il v) := by
  unfold beforeR at h
  by_cases al : alower l r = true
  · simp only [al, ite_true] at h
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    dsimp only at h ⊢
    cases lo' with
    | none => cases lo <;> simp [alower] at al
    | some y =>
      by_cases q : oeqB lo (some y) = true
      · cases lo with
        | none => simp [oeqB] at q
        | some x =>
          have e : vc x y = .eq := by simpa [oeqB] using q
          simp only [alower, e, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at al
          simp only [q, al, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
          subst h
          simp only [optC, allowsC, al]
          exact point_low x y v e
      · simp only [q, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        simp only [optC, allowsC, allowsR, high_flip]
  · simp only [al, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    cases lw : lowOK l.lo l.il v
    · rfl
    · have := low_sub r l v (by simpa using al) lw
      simp [optC, this]

theorem after_allows (l r : RM) (v : VS) (a : Option CM) (h : afterR l r = some a) :
    optC a v = (highOK l.hi l.ih v && !highOK r.hi r.ih v) := by
  unfold afterR at h
  by_cases ah : ahigher l r = true
  · simp only [ah, ite_true] at h
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    dsimp only at h ⊢
    cases hi' with
    | none => cases hi <;> simp [ahigher] at ah
    | some y =>
      by_cases q : oeqB hi (some y) = true
      · cases hi with
        | none => simp [oeqB] at q
        | some x =>
          have e : vc x y = .eq := by simpa [oeqB] using q
          simp only [ahigher, e, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at ah
          simp only [q, ah, Bool.not_false, Bool.and_self, ite_true, Option.some.injEq] at h
          subst h
          simp only [optC, allowsC, ah]
          exact point_high x y v e
      · simp only [q, Bool.false_eq_true, ite_false, Option.some.injEq] at h
        subst h
        simp only [optC, allowsC, allowsR, low_flip, Bool.and_comm]
  · simp only [ah, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    cases hw : highOK l.hi l.ih v
    · rfl
    · have := high_sub r l v (by simpa using ah) hw
      simp [optC, this]

theorem before_some (l r : RM) : ∃ b, beforeR l r = some b := by
  unfold beforeR
  by_cases al : alower l r = true
  · simp only [al, ite_true]
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    by_cases q : oeqB lo lo' = true
    · simp only [q, ite_true]
      cases lo <;> cases lo' <;> simp [oeqB, alower] at q al ⊢
      rename_i x y
      simp [q] at al
      simp [al]
    · simp [q]
  · simp [al]

theorem after_some (l r : RM) : ∃ a, afterR l r = some a := by
  unfold afterR
  by_cases ah : ahigher l r = true
  · simp only [ah, ite_true]
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    by_cases q : oeqB hi hi' = true
    · simp only [q, ite_true]
      cases hi <;> cases hi' <;> simp [oeqB, ahigher] at q ah ⊢
      rename_i x y
      simp [q] at ah
      simp [ah]
    · simp [q]
  · simp [ah]

theorem diff_some (l r : RM) : ∃ d, diffR l r = some d := by
  unfold diffR
  obtain ⟨b, hb⟩ := before_some l r
  obtain ⟨a, ha⟩ := after_some l r
  split
  · simp [hb, ha]
  · simp

theorem before_acc (l r : RM) (lk : l.ok) (rk : r.ok) (c : CM) (h : beforeR l r = some (some c)) : AccOK c := by
  unfold beforeR at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; rename_i a ha _; have h1 : bok l.lo := lk.1; rw [ha] at h1; exact h1
        · cases h
      · cases h
    · cases h; exact ⟨lk.1, rk.1⟩
  · cases h

theorem after_acc (l r : RM) (lk : l.ok) (rk : r.ok) (c : CM) (h : afterR l r = some (some c)) : AccOK c := by
  unfold afterR at h
  split at h
  · split at h
    · split at h
      · split at h
        · cases h; rename_i a ha _; have h1 : bok l.hi := lk.2; rw [ha] at h1; exact h1
        · cases h
      · cases h
    · cases h; exact ⟨rk.2, lk.2⟩
  · cases h

theorem parts_ok (l r : RM) (lk : l.ok) (rk : r.ok) (b a : Option CM) (hb : beforeR l r = some b)
    (ha : afterR l r = some a) : PartsOK b a := by
  intro c hc
  cases b <;> cases a <;> simp [partsL] at hc
  · subst hc; exact after_acc l r lk rk _ ha
  · subst hc; exact before_acc l r lk rk _ hb
  · rcases hc with rfl | rfl
    · exact before_acc l r lk rk _ hb
    · exact after_acc l r lk rk _ ha

open Elixir.HexSolver in
theorem diff_code (n : Nat) (l r : RM) (lk : l.ok) (rk : r.ok) (d : DM) (h : diffR l r = some d) :
    Constraint.«difference/2» (DT (n + 2)) l.term r.term = .ok d.term := by
  obtain ⟨b, hb⟩ := before_some l r
  obtain ⟨a, ha⟩ := after_some l r
  rw [diff_parts_code (DT (n + 2)) (DT (n + 1)) rfl (n + 1) rfl l r b a hb ha]
  unfold diffR at h
  by_cases an : anyR l r = true
  · simp only [an, ite_true, hb, ha, Option.some.injEq] at h ⊢
    subst h
    rw [from_list_code n _ (parts_ok l r lk rk b a hb ha), joinD_term]
  · simp only [an, Bool.false_eq_true, ite_false, Option.some.injEq] at h ⊢
    subst h
    rfl

theorem diff_model (l r : RM) (v : VS) (hv : VOK v) (lk : l.ok) (rk : r.ok) (d : DM) (h : diffR l r = some d) :
    allowsD d v = (allowsR l v && !allowsR r v) := by
  unfold diffR at h
  by_cases an : anyR l r = true
  · obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a, ha⟩ := after_some l r
    simp only [an, ite_true, hb, ha, Option.some.injEq] at h
    subst h
    rw [join_allows b a (parts_ok l r lk rk b a hb ha) v hv, before_allows l r v b hb, after_allows l r v a ha]
    simp only [anyR, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true] at an
    have g1 := gap_slower l r v an.2
    have g2 := gap_slower r l v an.1
    simp only [allowsR]
    revert g1 g2
    cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
      cases highOK r.hi r.ih v <;> simp
  · simp only [an, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    simp only [anyR, Bool.and_eq_true, Bool.not_eq_eq_eq_not, Bool.not_true, not_and, Bool.not_eq_false] at an
    have d : (highOK l.hi l.ih v && lowOK r.lo r.il v) = false ∨ (highOK r.hi r.ih v && lowOK l.lo l.il v) = false := by
      by_cases s : slower r l = true
      · exact .inr (disjoint r l v s)
      · exact .inl (disjoint l r v (by simpa using an (by simpa using s)))
    simp only [allowsD, allowsC, allowsR]
    revert d
    cases lowOK l.lo l.il v <;> cases highOK l.hi l.ih v <;> cases lowOK r.lo r.il v <;>
      cases highOK r.hi r.ih v <;> simp

@[reducible] def unionT (a b : Term) : Term :=
  .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Union"), (.atom "ranges", Term.list [a, b])]

open Elixir.HexSolver in
theorem allows_union_code (n : Nat) (a b : CM) (v : VS) :
    Constraint.«allows?/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (unionT a.term b.term) v.term =
      .ok (boolT (allowsC a v || allowsC b v)) := by
  obtain ⟨v1, v2, v3, v4⟩ := v
  simp only [Constraint.«allows?/2», unionT]
  hs_maps
  simp only [Elixir.Enum.«any?/2», Elixir.Enum.«predicate_list/3», Term.list, allows_fun,
    constraint_allows_code]
  cases allowsC a (v1, v2, v3, v4) <;> cases allowsC b (v1, v2, v3, v4) <;>
    simp [Erlang.erlang.«is_list/1», Erlang.erlang.«not/1», Term.isMember]

theorem allows_diff_code (n : Nat) (d : DM) (v : VS) :
    Elixir.HexSolver.Constraint.«allows?/2» (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) d.term v.term =
      .ok (boolT (allowsD d v)) := by
  cases d with
  | one c => exact constraint_allows_code _ c v
  | two a b => exact allows_union_code n a b v

open Elixir.HexSolver.Constraints in
theorem difference_range_allows (left right version : Term)
    (requires : «difference_range_allows:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_range_allows:ensures/3» Erlang.program.fun_table depth left right version = .ok Term.true := by
  simp only [«difference_range_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨l, hl, -, lk, -⟩ := range_rm hl
  obtain ⟨r, hr, -, rk, -⟩ := range_rm hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  obtain ⟨d, hd⟩ := diff_some l r
  refine ⟨2, fun depth hd2 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «difference_range_allows:ensures/3», hl, hr, hw, bind, Except.bind,
    diff_code n l r lk rk d hd, allows_diff_code, allows_code, not_boolT, andAlso_ok_boolT, boolT_eq_boolT,
    diff_model l r w wk lk rk d hd, beq_self_eq_true]
  rfl

/-- `valid_part?/1`: ranges are valid, other constraints are accepted. -/
def validC : CM → Bool
  | .range r => validR r
  | _ => true

/-- `strictly_lower?/2` on versions and ranges. -/
def slowerC : CM → CM → Bool
  | .ver a, .ver b => vc a b == .lt
  | .range r, .ver b => match r.hi with
    | some h => vc h b == .lt
    | none => false
  | .ver a, .range r => match r.lo with
    | some m => vc a m == .lt
    | none => false
  | .range l, .range r => slower l r
  | _, _ => false

open Elixir.HexSolver.Constraints in
theorem valid_part_code (c : CM) : «valid_part?/1» c.term = .ok (boolT (validC c)) := by
  cases c with
  | empty => simp [«valid_part?/1», validC, Term.getMapKeys]
  | ver w => simp [«valid_part?/1», validC, Term.getMapKeys]
  | range r =>
    have := valid_code r
    simp only [«valid_part?/1», validC]
    hs_maps
    exact this
  | any => simp [«valid_part?/1», validC, Term.getMapKeys, Range.«valid?/1», Range.«version_compare/2»]

open Elixir.HexSolver.Constraints in
theorem slower_vv_code (a b : VS) :
    Range.«strictly_lower?/2» (CM.ver a).term (CM.ver b).term = .ok (boolT (slowerC (.ver a) (.ver b))) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Range.«strictly_lower?/2», CM.term, VS.term]
  hs_maps
  hs_vers
  hs_bool
  simp only [slowerC, vc, VS.key]

open Elixir.HexSolver.Constraints in
theorem slower_rv_code (r : RM) (b : VS) :
    Range.«strictly_lower?/2» (CM.range r).term (CM.ver b).term = .ok (boolT (slowerC (.range r) (.ver b))) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨b1, b2, b3, b4⟩ := b
  simp only [Range.«strictly_lower?/2», CM.term, VS.term]
  hs_maps
  split
  · rename_i heq; simp at heq
  cases hi <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;> simp only [slowerC, vc, VS.key] <;>
    hs_ord

open Elixir.HexSolver.Constraints in
theorem slower_vr_code (a : VS) (r : RM) :
    Range.«strictly_lower?/2» (CM.ver a).term (CM.range r).term = .ok (boolT (slowerC (.ver a) (.range r))) := by
  obtain ⟨lo, hi, il, ih⟩ := r
  obtain ⟨a1, a2, a3, a4⟩ := a
  simp only [Range.«strictly_lower?/2», CM.term, VS.term]
  hs_maps
  split
  · rename_i heq; simp at heq
  split
  · rename_i heq; simp at heq
  cases lo <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;> simp only [slowerC, vc, VS.key] <;>
    hs_ord

theorem valid_parts_one (c : CM) : «valid_parts?/1» (DM.one c).term = «valid_part?/1» c.term := by
  cases c <;> simp only [«valid_parts?/1», DM.term] <;> (try hs_maps) <;> rfl

open Elixir.HexSolver.Constraints in
theorem valid_parts_two (a b : CM) :
    «valid_parts?/1» (DM.two a b).term =
      Except.andAlso (Except.andAlso («valid_part?/1» a.term) («valid_part?/1» b.term) true)
        (Range.«strictly_lower?/2» a.term b.term) true := by
  simp only [DM.term, «valid_parts?/1», Term.list]
  hs_maps

open Elixir.HexSolver.Constraints in
theorem slowerC_code (a b : CM) (ha : (∃ x, a = .ver x) ∨ (∃ r, a = .range r))
    (hb : (∃ x, b = .ver x) ∨ (∃ r, b = .range r)) :
    Range.«strictly_lower?/2» a.term b.term = .ok (boolT (slowerC a b)) := by
  rcases ha with ⟨x, rfl⟩ | ⟨l, rfl⟩ <;> rcases hb with ⟨w, rfl⟩ | ⟨r, rfl⟩
  · exact slower_vv_code x w
  · exact slower_vr_code x r
  · exact slower_rv_code l w
  · exact slower_code l r

/-- A version, or a range in the canonical form of `normalize/1`. -/
def CanonP : CM → Prop
  | .ver x => VOK x
  | .range y => CanonR y ∧ y.ok
  | _ => False

theorem highOK_congr (hi : Option VS) (ih : Bool) {u w : VS} (e : vc u w = .eq) :
    highOK hi ih u = highOK hi ih w := by
  cases hi <;> simp only [highOK, vc_eq_left e]

theorem lowOK_congr (lo : Option VS) (il : Bool) {u w : VS} (e : vc u w = .eq) :
    lowOK lo il u = lowOK lo il w := by
  cases lo <;> simp only [lowOK, vc_eq_right e]

/-- A canonical range allows each version between two it allows. -/
theorem allows_between (y : RM) (u w : VS) (hu : lowOK y.lo y.il u = true) (hw : allowsR y w = true)
    (le : vc u w ≠ .gt) : allowsR y u = true := by
  simp only [allowsR, Bool.and_eq_true] at hw ⊢
  refine ⟨hu, ?_⟩
  cases e : vc u w
  · exact highOK_mono hw.2 e
  · rw [highOK_congr _ _ e]; exact hw.2
  · exact absurd e le

theorem canon_hi_mem (y : RM) (yc : CanonR y) (yk : y.ok) (h : VS) (hh : y.hi = some h) (hi : y.ih = true) :
    allowsR y h = true := by
  obtain ⟨v, -, hv, -, -, av, -⟩ := two_of_canon y yc yk
  have hk : VOK h := by have := yk.2; rw [hh] at this; exact this
  have vh : vc v h ≠ .gt := by
    simp only [allowsR, Bool.and_eq_true] at av
    have := av.2; rw [hh, hi] at this; simp only [highOK] at this
    revert this; cases vc v h <;> simp
  have lw : lowOK y.lo y.il h = true := by
    simp only [allowsR, Bool.and_eq_true] at av
    cases e : vc v h
    · exact lowOK_mono av.1 e
    · rw [← lowOK_congr _ _ e]; exact av.1
    · exact absurd e vh
  simp only [allowsR, lw, hh, hi, highOK, vc_refl, Bool.true_and]

theorem canon_lo_mem (y : RM) (yc : CanonR y) (yk : y.ok) (m : VS) (hm : y.lo = some m) (hi : y.il = true) :
    allowsR y m = true := by
  obtain ⟨v, -, hv, -, -, av, -⟩ := two_of_canon y yc yk
  have mv : vc m v ≠ .gt := by
    simp only [allowsR, Bool.and_eq_true] at av
    have := av.1; rw [hm, hi] at this; simp only [lowOK] at this
    revert this; cases vc m v <;> simp
  exact allows_between y m v (by rw [hm, hi]; simp [lowOK, vc_refl]) av mv

/-- The maximum of a canonical range below a version is at most that version. -/
theorem canon_hi_le (y : RM) (yc : CanonR y) (yk : y.ok) (g : VS) (hg : VOK g)
    (below : ∀ v, VOK v → allowsR y v = true → vc v g = .lt) :
    ∃ h, y.hi = some h ∧ vc h g ≠ .gt ∧ (y.ih = true → vc h g = .lt) := by
  obtain ⟨w, -, hw, -, -, aw, -⟩ := two_of_canon y yc yk
  have lw : lowOK y.lo y.il w = true := by simp only [allowsR, Bool.and_eq_true] at aw; exact aw.1
  have wg := below w hw aw
  cases hh : y.hi with
  | none =>
    have : allowsR y g = true := by
      simp only [allowsR, hh, highOK, Bool.and_true]; exact lowOK_mono lw wg
    have := below g hg this; rw [vc_refl] at this; cases this
  | some h =>
    refine ⟨h, rfl, ?_, ?_⟩
    · intro hgt
      have gh : vc g h = .lt := by rw [vc_swap, hgt]; rfl
      have : allowsR y g = true := by
        simp only [allowsR, hh, Bool.and_eq_true]
        refine ⟨lowOK_mono lw wg, highOK_excl gh _⟩
      have := below g hg this; rw [vc_refl] at this; cases this
    · intro hi
      exact below h (by have := yk.2; rw [hh] at this; exact this) (canon_hi_mem y yc yk h hh hi)

/-- The minimum of a canonical range above a version is at least that version. -/
theorem canon_lo_ge (z : RM) (zc : CanonR z) (zk : z.ok) (g : VS) (hg : VOK g)
    (above : ∀ w, VOK w → allowsR z w = true → vc g w = .lt) :
    ∃ m, z.lo = some m ∧ vc g m ≠ .gt ∧ (z.il = true → vc g m = .lt) := by
  obtain ⟨w, -, hw, -, -, aw, -⟩ := two_of_canon z zc zk
  have hw' : highOK z.hi z.ih w = true := by simp only [allowsR, Bool.and_eq_true] at aw; exact aw.2
  cases hl : z.lo with
  | none =>
    have : allowsR z minV = true := by
      simp only [allowsR, hl, lowOK, Bool.true_and]
      cases e : vc minV w
      · exact highOK_mono hw' e
      · rw [highOK_congr _ _ e]; exact hw'
      · exact absurd e (min_least w hw)
    have := above minV minV_ok this
    have := min_least g hg
    rw [vc_swap] at this; simp_all [Ordering.swap]
  | some m =>
    have hm : VOK m := by have := zk.1; rw [hl] at this; exact this
    refine ⟨m, rfl, ?_, ?_⟩
    · intro hgt
      -- `m < g`, so `nextV m` is in `z` and at most `g`
      have mg : vc m g = .lt := by rw [vc_swap, hgt]; rfl
      have nm := next_least m g hm.2.2.2 hg.2.2.2 mg
      have mw : vc m w = .lt := by
        have := above w hw aw
        exact vc_lt_trans' mg this
      have nw := next_least m w hm.2.2.2 hw.2.2.2 mw
      have : allowsR z (nextV m) = true := by
        apply allows_between z (nextV m) w _ aw nw
        rw [hl]
        cases z.il <;> simp [lowOK, next_lt m hm.2.2.2]
      have := above (nextV m) (nextV_ok hm) this
      exact nm (by rw [vc_swap, this]; rfl)
    · intro il
      exact above m hm (canon_lo_mem z zc zk m hl il)

/-- Canonical pieces with a version between them are strictly ordered. -/
theorem slower_of_gap (p q : CM) (hp : CanonP p) (hq : CanonP q) (g : VS) (hg : VOK g)
    (below : ∀ v, VOK v → allowsC p v = true → vc v g = .lt)
    (above : ∀ w, VOK w → allowsC q w = true → vc g w = .lt) : slowerC p q = true := by
  cases p with
  | ver a =>
    have ag := below a hp (by simp [allowsC, vc_refl])
    cases q with
    | ver b =>
      have gb := above b hq (by simp [allowsC, vc_refl])
      simp [slowerC, vc_lt_trans' ag gb]
    | range z =>
      obtain ⟨m, hm, gm, -⟩ := canon_lo_ge z hq.1 hq.2 g hg (fun w hw h => above w hw h)
      simp [slowerC, hm, vc_lt_le ag gm]
    | _ => exact hq.elim
  | range y =>
    obtain ⟨h, hh, hgle, hlt⟩ := canon_hi_le y hp.1 hp.2 g hg (fun v hv a => below v hv a)
    cases q with
    | ver b =>
      have gb := above b hq (by simp [allowsC, vc_refl])
      simp [slowerC, hh, vc_le_lt hgle gb]
    | range z =>
      obtain ⟨m, hm, gm, mlt⟩ := canon_lo_ge z hq.1 hq.2 g hg (fun w hw a => above w hw a)
      simp only [slowerC, slower, hh, hm]
      cases e : vc h m
      · rfl
      · have hg' : vc h g = .eq := by
          cases e2 : vc h g
          · exact absurd (vc_lt_le e2 gm) (by rw [e]; simp)
          · rfl
          · exact absurd e2 hgle
        cases ih : y.ih
        · rfl
        · have := hlt ih; rw [hg'] at this; cases this
      · exact absurd (vc_le_trans hgle gm) (by rw [e]; simp)
    | _ => exact hq.elim
  | _ => exact hp.elim

/-- What `normalize/1` returns for a constraint it accepts is a canonical piece, or empty. -/
theorem normC_canon (c : CM) (hc : AccOK c) : normC c = .empty ∨ CanonP (normC c) := by
  cases c with
  | ver x => exact .inr hc
  | empty => exact hc.elim
  | range r =>
    cases e : normR r with
    | range y => exact .inr (by simp only [normC, e]; exact canon_normR r hc y e)
    | empty => exact .inl (by simp [normC, e])
    | ver x => exact .inr (by simp only [normC, e, CanonP]; exact normR_ver_ok r hc x e)
    | any => exact absurd e (normR_ne_any r)
  | any =>
    cases e : normR RM.unbounded with
    | range y => exact .inr (by simp only [normC, e]; exact canon_normR _ unbounded_ok y e)
    | empty => exact .inl (by simp [normC, e])
    | ver x => exact .inr (by simp only [normC, e, CanonP]; exact normR_ver_ok _ unbounded_ok x e)
    | any => exact absurd e (normR_ne_any _)

theorem canonP_valid (c : CM) (h : CanonP c) : validC c = true := by
  cases c with
  | range y =>
    obtain ⟨v, -, -, -, -, av, -⟩ := two_of_canon y h.1 h.2
    exact valid_of_allows y v av
  | _ => rfl

theorem canonP_shape {c : CM} (h : CanonP c) : (∃ x, c = .ver x) ∨ (∃ r, c = .range r) := by
  cases c with
  | ver x => exact .inl ⟨x, rfl⟩
  | range r => exact .inr ⟨r, rfl⟩
  | _ => exact h.elim

theorem below_low {lo : Option VS} {il : Bool} {v g : VS} (hv : lowOK lo il v = false) (hg : lowOK lo il g = true) :
    vc v g = .lt := by
  cases lo with
  | none => simp [lowOK] at hv
  | some m =>
    simp only [lowOK] at hv hg
    have mg : vc m g ≠ .gt := by revert hg; cases vc m g <;> simp
    cases e1 : vc m v
    · simp [e1] at hv
    · simp only [e1] at hv
      have vm : vc v m = .eq := by rw [vc_swap, e1]; rfl
      rw [vc_eq_left vm]
      revert hg; rw [hv]; cases vc m g <;> simp
    · have vm : vc v m = .lt := by rw [vc_swap, e1]; rfl
      exact vc_lt_le vm mg

theorem above_high {hi : Option VS} {ih : Bool} {g w : VS} (hg : highOK hi ih g = true) (hw : highOK hi ih w = false) :
    vc g w = .lt := by
  cases hi with
  | none => simp [highOK] at hw
  | some h =>
    simp only [highOK] at hg hw
    have gh : vc g h ≠ .gt := by revert hg; cases vc g h <;> simp
    cases e1 : vc w h
    · simp [e1] at hw
    · simp only [e1] at hw
      rw [vc_eq_right e1]
      revert hg; rw [hw]; cases vc g h <;> simp
    · have hw' : vc h w = .lt := by rw [vc_swap, e1]; rfl
      exact vc_le_lt gh hw'

theorem fromLs_mem {cs : List CM} {p : CM} (h : p ∈ fromLs cs) : ∃ c ∈ cs, p = normC c ∧ p.isEmpty = false := by
  simp only [fromLs, List.mem_filter, List.mem_map, Bool.not_eq_true'] at h
  obtain ⟨⟨c, hc, rfl⟩, e⟩ := h
  exact ⟨c, hc, rfl, e⟩

theorem fromLs_canon (cs : List CM) (h : ∀ c ∈ cs, AccOK c) : ∀ p ∈ fromLs cs, CanonP p := by
  intro p hp
  obtain ⟨c, hc, rfl, e⟩ := fromLs_mem hp
  rcases normC_canon c (h c hc) with h' | h'
  · rw [h'] at e; cases e
  · exact h'

theorem diff_valid (l r : RM) (lv : validR l = true) (lk : l.ok) (rc : CanonR r) (rk : r.ok) (d : DM)
    (h : diffR l r = some d) : «valid_parts?/1» d.term = .ok Term.true := by
  unfold diffR at h
  by_cases an : anyR l r = true
  · obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a, ha⟩ := after_some l r
    simp only [an, ite_true, hb, ha, Option.some.injEq] at h
    subst h
    have ok := parts_ok l r lk rk b a hb ha
    have canon := fromLs_canon _ ok
    obtain ⟨g, -, hg, -, -, ag, -⟩ := two_of_canon r rc rk
    simp only [allowsR, Bool.and_eq_true] at ag
    unfold joinD
    generalize e : fromLs (partsL b a) = ps at canon
    match ps, e with
    | [], _ => rw [dmOf, valid_parts_one, valid_part_code]; rfl
    | [p], _ =>
      rw [dmOf, valid_parts_one, valid_part_code, canonP_valid p (canon p (by simp))]; rfl
    | [p, q], e =>
      have cp := canon p (by simp)
      have cq := canon q (by simp)
      -- `p` comes from the part below `r` and `q` from the part above it
      have len := fromLs_length (partsL b a)
      rw [e] at len
      cases b with
      | none => cases a <;> simp [partsL] at len
      | some b' =>
        cases a with
        | none => simp [partsL] at len
        | some a' =>
          have bk := ok b' (by simp [partsL])
          have ak := ok a' (by simp [partsL])
          simp only [partsL, fromLs] at e
          cases eb : (normC b').isEmpty <;> cases ea : (normC a').isEmpty <;> simp [eb, ea] at e
          obtain ⟨rfl, rfl⟩ := e
          have below : ∀ v, VOK v → allowsC (normC b') v = true → vc v g = .lt := by
            intro v hv av
            rw [allows_normC b' bk v hv] at av
            have := before_allows l r v (some b') hb
            simp only [optC, av] at this
            have := (Bool.and_eq_true _ _).mp this.symm
            exact below_low (by simpa using this.2) ag.1
          have above : ∀ w, VOK w → allowsC (normC a') w = true → vc g w = .lt := by
            intro w hw aw
            rw [allows_normC a' ak w hw] at aw
            have := after_allows l r w (some a') ha
            simp only [optC, aw] at this
            have := (Bool.and_eq_true _ _).mp this.symm
            exact above_high ag.2 (by simpa using this.2)
          have sl := slower_of_gap _ _ cp cq g hg below above
          rw [dmOf, valid_parts_two, valid_part_code, valid_part_code, canonP_valid _ cp, canonP_valid _ cq,
            slowerC_code _ _ (canonP_shape cp) (canonP_shape cq), sl]
          rfl
    | _ :: _ :: _ :: _, e =>
      have := fromLs_length (partsL b a)
      rw [e] at this
      cases b <;> cases a <;> simp [partsL] at this
  · simp only [an, Bool.false_eq_true, ite_false, Option.some.injEq] at h
    subst h
    rw [valid_parts_one, valid_part_code]
    simp only [validC, lv]
    rfl

theorem difference_range_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_range_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_range_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «difference_range_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, cr⟩ := requires
  obtain ⟨l, hl, lv, lk, -⟩ := range_rm hl
  obtain ⟨r, hr, -, rk, -, rc⟩ := range_canon hr cr
  obtain ⟨d, hd⟩ := diff_some l r
  refine ⟨2, fun depth hd2 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «difference_range_valid:ensures/2», hl, hr, bind, Except.bind,
    diff_code n l r lk rk d hd]
  exact diff_valid l r lv lk rc rk d hd

/-! ### A range and a version -/

/-- A range's fields with `min`, `max`, `include_min` and `include_max` given. -/
@[reducible] def rfields (lo hi il ih : Term) : List (Term × Term) :=
  [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range"), (.atom "min", lo), (.atom "max", hi),
    (.atom "include_min", il), (.atom "include_max", ih)]

/-- `%{r | include_min: false}`. -/
@[reducible] def RM.minOff (r : RM) : Term :=
  .map (rfields (bterm r.lo) (bterm r.hi) (.atom "false") (boolT r.ih))

/-- `%{r | include_max: false}`. -/
@[reducible] def RM.maxOff (r : RM) : Term :=
  .map (rfields (bterm r.lo) (bterm r.hi) (boolT r.il) (.atom "false"))

/-- `%{r | max: x, include_max: false}`. -/
@[reducible] def RM.below (r : RM) (x : VS) : Term :=
  .map (rfields (bterm r.lo) x.term (boolT r.il) (.atom "false"))

/-- `%{r | min: x, include_min: false}`. -/
@[reducible] def RM.above (r : RM) (x : VS) : Term :=
  .map (rfields x.term (bterm r.hi) (.atom "false") (boolT r.ih))

/-- Both bounds of `r` are the version `x`. -/
def bothR (r : RM) (x : VS) : Bool := oeqB r.lo (some x) && oeqB r.hi (some x)

theorem bound_eq_code (o : Option VS) (x : VS) :
    Erlang.erlang.«==/2» (bterm o) x.term = .ok (boolT (oeqB o (some x))) := by
  obtain ⟨a, b, c, p⟩ := x
  cases o with
  | none => exact nil_eq_ver a b c p
  | some y =>
    obtain ⟨a', b', c', p'⟩ := y
    simp only [bterm, VS.term, version_eq, oeqB, vc, VS.key]
    cases tcmp (key a' b' c' p') (key a b c p) <;> simp

/-- The model of `difference/2` on a range and a version. -/
def diffV (l : RM) (x : VS) : DM :=
  if allowsR l x then
    if bothR l x then .one .empty
    else if oeqB l.lo (some x) then .one (normR { l with il := false })
    else if oeqB l.hi (some x) then .one (normR { l with ih := false })
    else dmOf (fromLs [.range { l with hi := some x, ih := false }, .range { l with lo := some x, il := false }])
  else .one (.range l)

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem diff_version_code' (D D' : Dispatcher) (hD : D.inner = some D') (n : Nat) (hn : D' = DT (n + 1)) (l : RM)
    (x : VS) (lk : l.ok) (xk : VOK x) :
    Constraint.«difference/2» D l.term x.term = .ok (diffV l x).term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD hn
  have e1 := bound_eq_code l.lo x
  have e2 := bound_eq_code l.hi x
  have n1 := normalize_code (DT (n + 1)) { l with il := false } lk.1 lk.2
  have n2 := normalize_code (DT (n + 1)) { l with ih := false } lk.1 lk.2
  have fl := from_list_code n [.range { l with hi := some x, ih := false }, .range { l with lo := some x, il := false }]
    (by
      intro c hc
      simp at hc
      rcases hc with rfl | rfl
      · exact ⟨lk.1, xk⟩
      · exact ⟨xk, lk.2⟩)
  have u1 := rm_update_hi l (some x)
  have u2 := rm_update_ih { l with hi := some x } false
  have u3 := rm_update_lo l (some x)
  have u4 := rm_update_il { l with lo := some x } false
  have u5 := rm_update_il l false
  have u6 := rm_update_ih l false
  try simp only [List.map_cons, List.map_nil, CM.term] at fl
  try simp only [bterm] at u1 u3
  simp only [Constraint.«difference/2»]
  hs_maps
  repeat (first | (split; (· rename_i heq; simp at heq; done)))
  simp only [allows_code]
  unfold diffV
  cases allowsR l x <;> simp only [boolT, Bool.false_eq_true, ite_true, ite_false]
  all_goals (try rfl)
  simp only [e1, e2, bothR, andAlso_ok_boolT]
  by_cases h1 : oeqB l.lo (some x) = true <;> by_cases h2 : oeqB l.hi (some x) = true <;>
    (try simp only [Bool.not_eq_true] at h1) <;> (try simp only [Bool.not_eq_true] at h2) <;>
    simp [h1, h2, Term.«true», u1, u2, u3, u4, u5, u6, n1, n2, fl,
      dmOf_term _ (Nat.le_trans (fromLs_length _) (by simp : [CM.range { l with hi := some x, ih := false },
        CM.range { l with lo := some x, il := false }].length ≤ 2))]

open Elixir.HexSolver in
theorem diff_version_code (n : Nat) (l : RM) (x : VS) (lk : l.ok) (xk : VOK x) :
    Constraint.«difference/2» (DT (n + 2)) l.term x.term = .ok (diffV l x).term :=
  diff_version_code' (DT (n + 2)) (DT (n + 1)) rfl n rfl l x lk xk

theorem minus_min (l : RM) (w x v : VS) (lo : l.lo = some w) (e : vc w x = .eq) (h : allowsR l x = true) :
    allowsR { l with il := false } v = (allowsR l v && !(vc v x == .eq)) := by
  obtain ⟨lo', hi, il, ih⟩ := l
  simp only at lo
  subst lo
  hs_keys (okeys hi ++ [w.key, x.key, v.key])
  revert e h
  cases hi <;> cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro e h <;> hs_omega

theorem minus_max (l : RM) (w x v : VS) (hi : l.hi = some w) (e : vc w x = .eq) (h : allowsR l x = true) :
    allowsR { l with ih := false } v = (allowsR l v && !(vc v x == .eq)) := by
  obtain ⟨lo, hi', il, ih⟩ := l
  simp only at hi
  subst hi
  hs_keys (okeys lo ++ [w.key, x.key, v.key])
  revert e h
  cases lo <;> cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro e h <;> hs_omega

set_option maxHeartbeats 1000000 in
theorem minus_split (l : RM) (x v : VS) (h : allowsR l x = true) :
    (allowsR { l with hi := some x, ih := false } v || allowsR { l with lo := some x, il := false } v) =
      (allowsR l v && !(vc v x == .eq)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys lo ++ okeys hi ++ [x.key, v.key])
  revert h
  cases lo <;> cases hi <;> cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro h <;>
    hs_omega

theorem minus_out (l : RM) (x v : VS) (h : allowsR l x = false) :
    allowsR l v = (allowsR l v && !(vc v x == .eq)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys lo ++ okeys hi ++ [x.key, v.key])
  revert h
  cases lo <;> cases hi <;> cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro h <;>
    hs_omega

/-- A range whose bounds are both the version allows only that version. -/
theorem minus_both (l : RM) (x v : VS) (s : bothR l x = true) (h : allowsR l x = true) :
    (allowsR l v && !(vc v x == .eq)) = false := by
  obtain ⟨lo, hi, il, ih⟩ := l
  cases lo <;> cases hi <;> simp [bothR, oeqB] at s
  rename_i a b
  hs_keys [a.key, b.key, x.key, v.key]
  revert s h
  cases il <;> cases ih <;> simp only [allowsR, lowOK, highOK] <;> hs_rank <;> intro s h <;> hs_omega

theorem diff_version_model (l : RM) (x v : VS) (lk : l.ok) (xk : VOK x) (hv : VOK v) :
    allowsD (diffV l x) v = (allowsR l v && !(vc v x == .eq)) := by
  unfold diffV
  by_cases a : allowsR l x = true
  · simp only [a, ite_true]
    by_cases s : bothR l x = true
    · simp only [s, ite_true]
      rw [minus_both l x v s a]; rfl
    simp only [s, Bool.false_eq_true, ite_false]
    by_cases m : oeqB l.lo (some x) = true
    · simp only [m, ite_true, allowsD]
      rw [allows_normR { l with il := false } lk.1 lk.2 v hv]
      obtain ⟨lo, hi, il, ih, alt⟩ := l
      cases lo with
      | none => simp [oeqB] at m
      | some w => exact minus_min _ w x v rfl (by simpa [oeqB] using m) a
    · by_cases n : oeqB l.hi (some x) = true
      · simp only [m, n, Bool.false_eq_true, ite_true, ite_false, allowsD]
        rw [allows_normR { l with ih := false } lk.1 lk.2 v hv]
        obtain ⟨lo, hi, il, ih, alt⟩ := l
        cases hi with
        | none => simp [oeqB] at n
        | some w => exact minus_max _ w x v rfl (by simpa [oeqB] using n) a
      · simp only [m, n, Bool.false_eq_true, ite_false]
        rw [allowsD_dmOf _ (Nat.le_trans (fromLs_length _) (by simp)),
          anyC_fromLs _ (by
            intro c hc
            simp at hc
            rcases hc with rfl | rfl
            · exact ⟨lk.1, xk⟩
            · exact ⟨xk, lk.2⟩) v hv]
        rw [← minus_split l x v a]
        simp [anyC, allowsC]
  · simp only [a, Bool.false_eq_true, ite_false, allowsD, allowsC]
    exact minus_out l x v (by simpa using a)

theorem ne_ordAtom_eq (o : Ordering) :
    Erlang.erlang.«/=/2» (ordAtom o) (.atom "eq") = .ok (boolT !(o == .eq)) := by
  cases o <;> simp [ordAtom, Erlang.erlang.«/=/2»]

open Elixir.HexSolver.Constraints in
theorem difference_version_allows (left right version : Term)
    (requires : «difference_version_allows:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_version_allows:ensures/3» Erlang.program.fun_table depth left right version = .ok Term.true := by
  simp only [«difference_version_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hx⟩, hv⟩ := requires
  obtain ⟨l, hl, -, lk, -⟩ := range_rm hl
  obtain ⟨x, hx, xk⟩ := version_vs hx
  obtain ⟨w, hw, wk⟩ := version_vs hv
  refine ⟨2, fun depth hd2 => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ n, depth = n + 2 := ⟨depth - 2, by omega⟩
  have tm := allows_diff_code (n + 1) (diffV l x) w
  rw [diff_version_model l x w lk xk wk] at tm
  simp only [Lynx.apply_eq, «difference_version_allows:ensures/3», hl, hx, hw, bind, Except.bind,
    diff_version_code n l x lk xk, tm, allows_code,
    elixir_compare, ne_ordAtom_eq, andAlso_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl


end HexSolverLaws