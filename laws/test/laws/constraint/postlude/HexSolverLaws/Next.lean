module

public import Lynx
public import HexSolverLaws.Versions
public import Elixir.HexSolverLaws.Constraints
public import Elixir.HexSolver.Constraints.Range
public import Elixir.Enum
public import Elixir.List
public import Elixir.HexSolver.Constraint
public import Erlang.program

set_option warningAsError true

@[expose] public section

open Lynx

/-!
The order of the versions `version?/1` accepts, whose fields are non-negative
integers and whose pre-release identifiers are non-negative integers and
binaries. In that order `nextV v` is the smallest version above `v`: `[0]` is
the smallest pre-release and every pre-release sorts below no pre-release, so
`1.0.1-0` follows `1.0.0`, and `pre ++ [0]` is the smallest pre-release above
`pre`. `predV` models `Range.predecessor/1`, which undoes `nextV`.
-/

namespace HexSolverLaws

open Elixir.HexSolverLaws.Constraints

abbrev VS := Int × Int × Int × Term

@[reducible] def VS.term (v : VS) : Term := ver v.1 v.2.1 v.2.2.1 v.2.2.2

def VS.key (v : VS) : Term := HexSolverLaws.key v.1 v.2.1 v.2.2.1 v.2.2.2

def vc (a b : VS) : Ordering := tcmp a.key b.key

@[reducible] def bterm : Option VS → Term
  | none => .atom "nil"
  | some v => v.term

/-- Pre-release identifiers as `version?/1` accepts them: non-negative integers and binaries. -/
inductive PreOK : Term → Prop
  | nil : PreOK .nil
  | int (n : Int) {t : Term} : 0 ≤ n → PreOK t → PreOK (.cons (.integer n) t)
  | bin (b : ByteArray) (v) {t : Term} : PreOK t → PreOK (.cons (.bitstring b 0 v) t)

theorem pre_ok : ∀ {p : Term}, «pre?/1» p = .ok Term.true → PreOK p
  | .nil, _ => .nil
  | .cons x t, h => by
    rw [«pre?/1».eq_def] at h
    simp only [Term.«true», Except.andAlso_eq_true, Except.orElse_eq_true] at h
    obtain ⟨hx, ht⟩ := h
    have pt := pre_ok ht
    cases x <;> simp [«non_neg_integer?/1», Erlang.erlang.«is_integer/1», Erlang.erlang.«is_binary/1»] at hx
    · exact .int _ (by omega) pt
    · rename_i b lb v
      split at hx
      · rename_i heq
        cases heq
        exact .bin _ _ pt
      · simp at hx
  | .integer _, h | .float _, h | .atom _, h | .reference _, h | .function _ _ _ _ _, h | .pid _, h
  | .tuple _, h | .map _, h | .bitstring _ _ _, h => by
    rw [«pre?/1».eq_def] at h; simp at h

theorem pre_eq {p q : Term} (hp : PreOK p) (hq : PreOK q) (h : tcmp p q = .eq) : p = q := by
  induction hp generalizing q with
  | nil =>
    cases hq with
    | nil => rfl
    | _ => unfold tcmp at h; rw [Term.compare_step] at h; simp [Term.Compare.compareStep] at h
  | int n _ _ ih =>
    cases hq with
    | nil => unfold tcmp at h; rw [Term.compare_step] at h; simp [Term.Compare.compareStep] at h
    | int m _ hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Ordering.then_eq_eq] at h
      simp only [Term.compare_integers, Int.compare_eq_eq] at h
      rw [h.1, ih hu h.2]
    | bin b v hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Ordering.then_eq_eq, Term.compare_step] at h
      simp [Term.Compare.compareStep] at h
  | bin b v _ ih =>
    cases hq with
    | nil => unfold tcmp at h; rw [Term.compare_step] at h; simp [Term.Compare.compareStep] at h
    | int m _ hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Ordering.then_eq_eq, Term.compare_step] at h
      simp [Term.Compare.compareStep] at h
    | bin b' v' hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Ordering.then_eq_eq] at h
      obtain ⟨hb, ht⟩ := h
      rw [Term.compare_step] at hb
      simp only [Term.Compare.compareStep] at hb
      have bits := Std.LawfulEqCmp.eq_of_compare hb
      have same : b = b' := by
        rw [← Term.Bitstring.pack_toBits_aligned b, ← Term.Bitstring.pack_toBits_aligned b', bits]
      subst same
      rw [ih hu ht]

/-- The flag of `key` that sorts versions without a pre-release last. -/
def flag (p : Term) : Int := if isNil p then 1 else 0

theorem key_cmp (a b c : Int) (p : Term) (a' b' c' : Int) (p' : Term) :
    tcmp (key a b c p) (key a' b' c' p') =
      (compare a a').then ((compare b b').then ((compare c c').then
        ((compare (flag p) (flag p')).then (tcmp p p')))) := by
  simp only [tcmp, key, flag, Term.compare_tuple, List.compareLex_cons_cons, List.compareLex_nil_nil,
    Array.size, List.length, Term.compare_integers]
  simp only [Ordering.then]
  generalize Term.compare (p.fuel p') p p' = o
  cases o <;> rfl

/-- `[0]` is the smallest non-empty pre-release. -/
theorem zero_le {q : Term} (hq : PreOK q) (ne : q ≠ .nil) : tcmp (.cons (.integer 0) .nil) q ≠ .gt := by
  cases hq with
  | nil => exact absurd rfl ne
  | int n hn ht =>
    unfold tcmp
    rw [Term.compare_cons, Term.compare_integers]
    cases ht with
    | nil => cases h : compare 0 n <;> simp_all [Ordering.then, Int.compare_eq_gt] <;> omega
    | _ =>
      rw [Term.compare_step]
      cases h : compare 0 n <;> simp_all [Ordering.then, Int.compare_eq_gt, Term.Compare.compareStep] <;> omega
  | bin b v ht =>
    unfold tcmp
    rw [Term.compare_cons, Term.compare_step]
    simp [Term.Compare.compareStep]

/-- `pre ++ [0]`. -/
def snoc0 : Term → Term
  | .cons h t => .cons h (snoc0 t)
  | _ => .cons (.integer 0) .nil

theorem snoc0_ok {p : Term} (hp : PreOK p) : PreOK (snoc0 p) := by
  induction hp with
  | nil => exact .int 0 (by omega) .nil
  | int n hn _ ih => exact .int n hn ih
  | bin b v _ ih => exact .bin b v ih

theorem snoc0_gt {p : Term} (hp : PreOK p) : tcmp p (snoc0 p) = .lt := by
  induction hp with
  | nil => unfold tcmp; rw [Term.compare_step]; simp [Term.Compare.compareStep, snoc0]
  | int n _ _ ih => unfold tcmp at *; simp only [snoc0]; rw [Term.compare_cons, Term.compare_self, ih]; rfl
  | bin b v _ ih => unfold tcmp at *; simp only [snoc0]; rw [Term.compare_cons, Term.compare_self, ih]; rfl

/-- No pre-release lies between `p` and `p ++ [0]`. -/
theorem snoc0_least {p q : Term} (hp : PreOK p) (hq : PreOK q) (h : tcmp p q = .lt) :
    tcmp (snoc0 p) q ≠ .gt := by
  induction hp generalizing q with
  | nil =>
    cases hq with
    | nil => simp [tcmp] at h
    | int n hn ht => exact zero_le (.int n hn ht) (by simp)
    | bin b v ht => exact zero_le (.bin b v ht) (by simp)
  | int n hn ht ih =>
    cases hq with
    | nil => unfold tcmp at h; rw [Term.compare_step] at h; simp [Term.Compare.compareStep] at h
    | int m hm hu =>
      unfold tcmp at h ⊢
      simp only [snoc0]
      rw [Term.compare_cons] at h ⊢
      cases e : Term.compare (Term.fuel (.integer n) (.integer m)) (.integer n) (.integer m) <;>
        simp only [e, Ordering.then] at h ⊢ <;> (try simp at h) <;> (try simp)
      exact ih hu h
    | bin b v hu =>
      unfold tcmp
      simp only [snoc0]
      rw [Term.compare_cons, Term.compare_step]
      simp [Term.Compare.compareStep]
  | bin b v ht ih =>
    cases hq with
    | nil => unfold tcmp at h; rw [Term.compare_step] at h; simp [Term.Compare.compareStep] at h
    | int m hm hu =>
      unfold tcmp at h
      rw [Term.compare_cons, Term.compare_step] at h
      simp [Term.Compare.compareStep] at h
    | bin b' v' hu =>
      unfold tcmp at h ⊢
      simp only [snoc0]
      rw [Term.compare_cons] at h ⊢
      cases e : Term.compare (Term.fuel (.bitstring b 0 v) (.bitstring b' 0 v')) (.bitstring b 0 v)
          (.bitstring b' 0 v') <;>
        simp only [e, Ordering.then] at h ⊢ <;> (try simp at h) <;> (try simp)
      exact ih hu h

/-- A version as `version?/1` accepts it. -/
def VOK (v : VS) : Prop := 0 ≤ v.1 ∧ 0 ≤ v.2.1 ∧ 0 ≤ v.2.2.1 ∧ PreOK v.2.2.2

/-- The smallest version above a version. -/
def nextV (v : VS) : VS :=
  match v.2.2.2 with
  | .nil => (v.1, v.2.1, v.2.2.1 + 1, .cons (.integer 0) .nil)
  | p => (v.1, v.2.1, v.2.2.1, snoc0 p)

/-- The smallest version, `0.0.0-0`. -/
def minV : VS := (0, 0, 0, .cons (.integer 0) .nil)

theorem vc_key (a b : VS) : vc a b =
    (compare a.1 b.1).then ((compare a.2.1 b.2.1).then ((compare a.2.2.1 b.2.2.1).then
      ((compare (flag a.2.2.2) (flag b.2.2.2)).then (tcmp a.2.2.2 b.2.2.2)))) :=
  key_cmp _ _ _ _ _ _ _ _

theorem nextV_nil (a b c : Int) : nextV (a, b, c, .nil) = (a, b, c + 1, .cons (.integer 0) .nil) := rfl

theorem nextV_cons (a b c : Int) (h t : Term) : nextV (a, b, c, .cons h t) = (a, b, c, snoc0 (.cons h t)) := rfl

theorem nextV_ok {v : VS} (hv : VOK v) : VOK (nextV v) := by
  obtain ⟨a, b, c, p⟩ := v
  obtain ⟨ha, hb, hc, hp⟩ := hv
  cases hp with
  | nil => exact ⟨ha, hb, show 0 ≤ c + 1 by simp only at hc; omega, .int 0 (by omega) .nil⟩
  | int n hn ht => exact ⟨ha, hb, hc, snoc0_ok (.int n hn ht)⟩
  | bin x y ht => exact ⟨ha, hb, hc, snoc0_ok (.bin x y ht)⟩

theorem minV_ok : VOK minV := ⟨by decide, by decide, by decide, .int 0 (by omega) .nil⟩

theorem flag_cons (h t : Term) : flag (.cons h t) = 0 := rfl

theorem flag_nil : flag .nil = 1 := rfl

theorem flag_snoc0 (p : Term) : flag (snoc0 p) = 0 := by
  cases p <;> rfl

theorem flag_ok {p : Term} (hp : PreOK p) : flag p = 1 ∨ flag p = 0 := by
  cases hp <;> simp [flag, isNil]

@[simp] theorem cmp01 : compare (0 : Int) 1 = .lt := by decide
@[simp] theorem cmp10 : compare (1 : Int) 0 = .gt := by decide
@[simp] theorem cmp00 : compare (0 : Int) 0 = .eq := by decide
@[simp] theorem cmp11 : compare (1 : Int) 1 = .eq := by decide

theorem tcmp_self (p : Term) : tcmp p p = .eq := Term.compare_self p

meta section

open Lean Elab Tactic in
/-- Case on the first term comparison in the goal or a hypothesis. -/
elab "hs_tcmp" : tactic => withMainContext do
  let mut types := #[← instantiateMVars (← getMainTarget)]
  for decl in ← getLCtx do
    unless decl.isImplementationDetail do
      types := types.push (← instantiateMVars decl.type)
  let some e := types.findSome? (·.find? (·.isAppOfArity ``HexSolverLaws.tcmp 2)) | throwError "no comparison left"
  let stx ← Lean.Elab.Term.exprToSyntax e
  evalTactic (← `(tactic| generalize $stx:term = o at *))
  evalTactic (← `(tactic| cases o))

end

theorem then_lt {x y : Ordering} : x.then y = .lt ↔ x = .lt ∨ (x = .eq ∧ y = .lt) := by
  cases x <;> cases y <;> simp [Ordering.then]

theorem then_ne_gt {x y : Ordering} : x.then y ≠ .gt ↔ x = .lt ∨ (x = .eq ∧ y ≠ .gt) := by
  cases x <;> cases y <;> simp [Ordering.then]

theorem nil_of_flag {q : Term} (hq : PreOK q) (f : flag q = 1) : q = .nil := by
  cases hq <;> simp_all [flag, isNil]

theorem zero_le_flag {q : Term} (hq : PreOK q) (f : flag q = 0) : tcmp (.cons (.integer 0) .nil) q ≠ .gt :=
  zero_le hq (by rintro rfl; simp [flag, isNil] at f)

/-- Decide a goal about lexicographic comparisons of integer fields. -/
macro "hs_lex" : tactic => `(tactic| (
  simp only [HexSolverLaws.then_lt, HexSolverLaws.then_ne_gt, Int.compare_eq_lt, Int.compare_eq_eq,
    HexSolverLaws.flag_cons, HexSolverLaws.flag_nil, HexSolverLaws.flag_snoc0, HexSolverLaws.tcmp_self] at *
  (repeat' hs_tcmp) <;> simp only [reduceCtorEq, ne_eq, not_false_eq_true, not_true_eq_false, and_true, and_false,
    true_and, false_and, or_false, false_or, true_or, or_true, eq_self_iff_true, true_implies, false_implies,
    imp_false] at * <;> omega))

theorem next_lt (v : VS) (hv : PreOK v.2.2.2) : vc v (nextV v) = .lt := by
  obtain ⟨a, b, c, p⟩ := v
  simp only at hv
  cases hv with
  | nil =>
    rw [nextV_nil, vc_key]
    hs_lex
  | int n hn ht =>
    rw [nextV_cons, vc_key]
    simp [flag_cons, flag_snoc0, snoc0_gt (.int n hn ht), Ordering.then]
  | bin x y ht =>
    rw [nextV_cons, vc_key]
    simp [flag_cons, flag_snoc0, snoc0_gt (.bin x y ht), Ordering.then]

/-- No version lies strictly between a version and `nextV` of it. -/
theorem next_least (v w : VS) (hv : PreOK v.2.2.2) (hw : PreOK w.2.2.2) (h : vc v w = .lt) :
    vc (nextV v) w ≠ .gt := by
  obtain ⟨a, b, c, p⟩ := v
  obtain ⟨a', b', c', q⟩ := w
  simp only at hv hw
  rw [vc_key] at h
  cases hv with
  | nil =>
    rw [nextV_nil, vc_key]
    rcases flag_ok hw with f | f
    · have := nil_of_flag hw f
      subst this
      hs_lex
    · have := zero_le_flag hw f
      hs_lex
  | int n hn ht =>
    rw [nextV_cons, vc_key]
    have := snoc0_least (.int n hn ht) hw
    rcases flag_ok hw with f | f <;> hs_lex
  | bin x y ht =>
    rw [nextV_cons, vc_key]
    have := snoc0_least (.bin x y ht) hw
    rcases flag_ok hw with f | f <;> hs_lex

/-- `0.0.0-0` is the smallest version. -/
theorem min_least (w : VS) (hw : VOK w) : vc minV w ≠ .gt := by
  obtain ⟨a', b', c', q⟩ := w
  obtain ⟨ha, hb, hc, hq⟩ := hw
  simp only at ha hb hc hq
  rw [minV, vc_key]
  rcases flag_ok hq with f | f
  · hs_lex
  · have := zero_le_flag hq f
    hs_lex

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

theorem lists_reverse_list (l : List Term) :
    Erlang.lists.«reverse/1» (Term.list l) = .ok (Term.list l.reverse) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | [_, _] => rfl
  | a :: b :: c :: rest =>
    have := reverse2_list (c :: rest) [b, a]
    show Erlang.lists.«reverse/1» (.cons a (.cons b (Term.list (c :: rest)))) = _
    rw [Erlang.lists.«reverse/1», this]
    · simp
    · intro h; cases h

theorem pre_list {p : Term} (hp : PreOK p) : ∃ l, p = Term.list l := by
  induction hp with
  | nil => exact ⟨[], rfl⟩
  | int n _ _ ih => obtain ⟨l, rfl⟩ := ih; exact ⟨.integer n :: l, rfl⟩
  | bin b v _ ih => obtain ⟨l, rfl⟩ := ih; exact ⟨.bitstring b 0 v :: l, rfl⟩

theorem is_list_list' (l : List Term) : Erlang.erlang.«is_list/1» (Term.list l) = .ok Term.true := by
  cases l <;> rfl

/-- `Enum.split(list, -1)` splits off the last element. -/
theorem split_last (D : Dispatcher) (l : List Term) (x : Term) :
    Elixir.Enum.«split/2» D (Term.list (l ++ [x])) (.integer (-1)) =
      .ok (.tuple #[Term.list l, Term.list [x]]) := by
  have rev := reverse_list D (l ++ [x])
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append] at rev
  have ge : Erlang.erlang.«>=/2» (.integer (-1)) (.integer 0) = .ok (.atom "false") := by
    simp only [Erlang.erlang.«>=/2», Term.compare_integers]; rfl
  have lt : Erlang.erlang.«</2» (.integer (-1)) (.integer 0) = .ok (.atom "true") := by
    simp only [Erlang.erlang.«</2», Term.compare_integers]; rfl
  have neg : Erlang.erlang.«-/1» (.integer (-1)) = .ok (.integer 1) := by
    simp only [Erlang.erlang.«-/1»]; rfl
  rw [Elixir.Enum.«split/2»]
  simp only [is_list_list', Erlang.erlang.«is_integer/1», ge, lt, Term.«true», andAlso_true,
    Lynx.Except.guard_ok, rev, neg, bind, Except.bind]
  have gt1 : Erlang.erlang.«>/2» (.integer 1) (.integer 0) = .ok (.atom "true") := by
    simp only [Erlang.erlang.«>/2», Term.compare_integers]; rfl
  have gt0 : Erlang.erlang.«>/2» (.integer 0) (.integer 0) = .ok (.atom "false") := by
    simp only [Erlang.erlang.«>/2», Term.compare_integers]; rfl
  have sub : Erlang.erlang.«-/2» (.integer 1) (.integer 1) = .ok (.integer 0) := by
    simp only [Erlang.erlang.«-/2»]; rfl
  rw [Term.list_cons, Elixir.Enum.«split_reverse_list/3»]
  simp only [gt1, sub, Lynx.Except.guard_ok, bind, Except.bind]
  rw [Elixir.Enum.«split_reverse_list/3»]
  cases h : l.reverse with
  | nil =>
    have : l = [] := List.reverse_eq_nil_iff.mp h
    subst this
    rfl
  | cons y ys =>
    have r := lists_reverse_list (y :: ys)
    rw [← h, List.reverse_reverse, h] at r
    simp [-Lynx.Except.guard_eq, gt0, r]
  all_goals simp

/-- An identifier is the integer `0`. -/
def isZero : Term → Bool
  | .integer 0 => true
  | _ => false

theorem isZero_iff {x : Term} : isZero x = true ↔ x = .integer 0 := by
  constructor
  · intro h
    unfold isZero at h
    split at h <;> simp_all
  · rintro rfl; rfl

/-- The model of `Range.predecessor/1`: the version `nextV` maps to the given one. -/
def predV (v : VS) : Option VS :=
  match v.2.2.2.properList? with
  | some [x] => if isZero x && decide (0 < v.2.2.1) then some (v.1, v.2.1, v.2.2.1 - 1, .nil) else none
  | some l =>
    if decide (2 ≤ l.length) && l.getLast?.map isZero == some true then
      some (v.1, v.2.1, v.2.2.1, Term.list l.dropLast)
    else none
  | none => none

theorem snoc0_list (l : List Term) : snoc0 (Term.list l) = Term.list (l ++ [.integer 0]) := by
  induction l with
  | nil => rfl
  | cons h t ih => simp only [List.cons_append, snoc0, ih]

theorem list_of_properList : ∀ {t : Term} {l : List Term}, t.properList? = some l → t = Term.list l
  | .nil, l, h => by simp [Term.properList?] at h; subst h; simp
  | .cons x tl, l, h => by
    simp only [Term.properList?] at h
    cases e : tl.properList? with
    | none => simp [e] at h
    | some xs => simp [e] at h; subst h; rw [list_of_properList e]
  | .integer _, _, h | .float _, _, h | .atom _, _, h | .reference _, _, h | .function _ _ _ _ _, _, h
  | .pid _, _, h | .tuple _, _, h | .map _, _, h | .bitstring _ _ _, _, h => by simp [Term.properList?] at h

theorem pred_next (v : VS) (hv : VOK v) : predV (nextV v) = some v := by
  obtain ⟨a, b, c, p⟩ := v
  obtain ⟨-, -, hc, hp⟩ := hv
  simp only at hc hp
  obtain ⟨l, rfl⟩ := pre_list hp
  cases l with
  | nil =>
    simp only [nextV_nil, predV]
    simp [Term.properList?, isZero, show 0 < c + 1 by omega]
  | cons h t =>
    simp only [nextV_cons, predV]
    rw [← Term.list_cons, snoc0_list, Term.properList?_list]
    split
    · rename_i x hx
      simp at hx
    · rename_i l _ heq
      cases heq
      simp only [List.length_cons, List.length_append, Bool.and_eq_true,
        decide_eq_true_eq, beq_iff_eq]
      rw [List.getLast?_concat, List.dropLast_concat]
      simp [isZero]
    · rename_i heq
      cases heq

theorem next_pred {v p : VS} (h : predV v = some p) : nextV p = v := by
  obtain ⟨a, b, c, q⟩ := v
  unfold predV at h
  simp only at h
  split at h
  · rename_i x hx
    have hq := list_of_properList hx
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    split at h
    · rename_i hz
      cases h
      obtain ⟨hz, hc⟩ := hz
      rw [isZero_iff] at hz
      subst hz hq
      simp [nextV_nil]
    · cases h
  · rename_i l hne hl
    have hq := list_of_properList hl
    split at h
    · rename_i hz
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, Option.map_eq_some_iff] at hz
      obtain ⟨len, x, hx, zx⟩ := hz
      rw [isZero_iff] at zx
      subst zx hq
      obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hx
      rw [List.dropLast_concat]
      cases ys with
      | nil => simp at len
      | cons y ys' =>
        show nextV (a, b, c, Term.cons y (Term.list ys')) = _
        rw [nextV_cons, ← Term.list_cons, snoc0_list]
    · cases h
  · cases h

theorem pre_dropLast : ∀ {l : List Term}, PreOK (Term.list l) → PreOK (Term.list l.dropLast)
  | [], _ => .nil
  | [_], _ => .nil
  | x :: y :: ys, h => by
    rw [List.dropLast_cons_cons]
    cases h with
    | int n hn ht => exact .int n hn (pre_dropLast ht)
    | bin b v ht => exact .bin b v (pre_dropLast ht)

theorem pred_ok {v p : VS} (hv : VOK v) (h : predV v = some p) : VOK p := by
  obtain ⟨a, b, c, q⟩ := v
  obtain ⟨ha, hb, hc, hq⟩ := hv
  unfold predV at h
  simp only at h ha hb hc hq
  split at h
  · split at h
    · rename_i hz
      cases h
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hz
      exact ⟨ha, hb, show 0 ≤ c - 1 by omega, .nil⟩
    · cases h
  · rename_i l _ hl
    split at h
    · cases h
      have hq' := list_of_properList hl
      subst hq'
      exact ⟨ha, hb, hc, pre_dropLast hq⟩
    · cases h
  · cases h

/-! ### Ranges and constraints -/

/-- A range. `alt` is the key order of the struct `%Range{max: max, include_max: true}`
builds, which `collapse/4` returns; other ranges have the key order of a struct
built with all four fields. -/
structure RM where
  lo : Option VS
  hi : Option VS
  il : Bool
  ih : Bool
  alt : Bool

/-- The fields of a range struct, in the key order of a struct built with all four fields. -/
@[reducible] def RM.stdEntries (r : RM) : List (Term × Term) :=
  [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range"), (.atom "min", bterm r.lo),
    (.atom "max", bterm r.hi), (.atom "include_min", boolT r.il), (.atom "include_max", boolT r.ih)]

@[reducible] def RM.entries (r : RM) : List (Term × Term) :=
  if r.alt then
    [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range"), (.atom "include_min", boolT r.il),
      (.atom "min", bterm r.lo), (.atom "max", bterm r.hi), (.atom "include_max", boolT r.ih)]
  else r.stdEntries

@[reducible] def RM.term (r : RM) : Term := .map r.entries

/-- The range struct with the key order of a struct built with all four fields. -/
@[reducible] def RM.std (r : RM) : Term := .map r.stdEntries

/-- The key order of a range struct doesn't change what its keys look up. -/
theorem rm_keys (r : RM) (ks : List Term) : Term.getMapKeys ks r.term = Term.getMapKeys ks r.std := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  cases alt
  · rfl
  · simp only [RM.entries, RM.stdEntries, ↓reduceIte, Term.getMapKeys]
    congr
    funext k
    simp only [List.find?_cons, Term.equalExact_eq_decide]
    by_cases h1 : Term.compareExact (Term.fuel k (.atom "__struct__")) k (.atom "__struct__") = .eq
    · simp [h1]
    by_cases h2 : Term.compareExact (Term.fuel k (.atom "include_min")) k (.atom "include_min") = .eq
    · have : k = .atom "include_min" := (Term.compareExact_eq_atom _ _).mp h2
      subst this; simp
    by_cases h3 : Term.compareExact (Term.fuel k (.atom "min")) k (.atom "min") = .eq
    · have : k = .atom "min" := (Term.compareExact_eq_atom _ _).mp h3
      subst this; simp
    by_cases h4 : Term.compareExact (Term.fuel k (.atom "max")) k (.atom "max") = .eq
    · have : k = .atom "max" := (Term.compareExact_eq_atom _ _).mp h4
      subst this; simp
    simp [h1, h2, h3, h4]

/-- The key order of a range struct doesn't change what a key looks up. -/
theorem rm_lookup (r : RM) (k : Term) : Term.mapLookup r.entries k = Term.mapLookup r.stdEntries k := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  cases alt
  · rfl
  · simp only [RM.entries, RM.stdEntries, ↓reduceIte, Term.mapLookup]
    simp only [List.find?_cons, Term.equalExact_eq_decide]
    by_cases h1 : Term.compareExact (Term.fuel k (.atom "__struct__")) k (.atom "__struct__") = .eq
    · simp [h1]
    by_cases h2 : Term.compareExact (Term.fuel k (.atom "include_min")) k (.atom "include_min") = .eq
    · have : k = .atom "include_min" := (Term.compareExact_eq_atom _ _).mp h2
      subst this; simp
    by_cases h3 : Term.compareExact (Term.fuel k (.atom "min")) k (.atom "min") = .eq
    · have : k = .atom "min" := (Term.compareExact_eq_atom _ _).mp h3
      subst this; simp
    by_cases h4 : Term.compareExact (Term.fuel k (.atom "max")) k (.atom "max") = .eq
    · have : k = .atom "max" := (Term.compareExact_eq_atom _ _).mp h4
      subst this; simp
    simp [h1, h2, h3, h4]

/-- The key order of a range struct doesn't change which field a key finds. -/
@[simp] theorem rm_find (r : RM) (k : Term) :
    List.find? (fun entry => decide (Term.compareExact (Term.fuel k entry.1) k entry.1 = .eq)) r.entries =
      List.find? (fun entry => decide (Term.compareExact (Term.fuel k entry.1) k entry.1 = .eq)) r.stdEntries := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  cases alt
  · rfl
  · simp only [RM.entries, RM.stdEntries, ↓reduceIte]
    simp only [List.find?_cons]
    by_cases h1 : Term.compareExact (Term.fuel k (.atom "__struct__")) k (.atom "__struct__") = .eq
    · simp [h1]
    by_cases h2 : Term.compareExact (Term.fuel k (.atom "include_min")) k (.atom "include_min") = .eq
    · have : k = .atom "include_min" := (Term.compareExact_eq_atom _ _).mp h2
      subst this; simp
    by_cases h3 : Term.compareExact (Term.fuel k (.atom "min")) k (.atom "min") = .eq
    · have : k = .atom "min" := (Term.compareExact_eq_atom _ _).mp h3
      subst this; simp
    by_cases h4 : Term.compareExact (Term.fuel k (.atom "max")) k (.atom "max") = .eq
    · have : k = .atom "max" := (Term.compareExact_eq_atom _ _).mp h4
      subst this; simp
    simp [h1, h2, h3, h4]

theorem rm_update_il (r : RM) (b : Bool) :
    Erlang.maps.«update/3» (.atom "include_min") (boolT b) r.term = .ok ({ r with il := b }).term := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  cases alt <;> simp [Erlang.maps.«update/3», Term.mapPut, Term.equalExact_eq_decide, RM.entries, RM.stdEntries]

theorem rm_update_ih (r : RM) (b : Bool) :
    Erlang.maps.«update/3» (.atom "include_max") (boolT b) r.term = .ok ({ r with ih := b }).term := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  cases alt <;> simp [Erlang.maps.«update/3», Term.mapPut, Term.equalExact_eq_decide, RM.entries, RM.stdEntries]

theorem rm_update_lo (r : RM) (o : Option VS) :
    Erlang.maps.«update/3» (.atom "min") (bterm o) r.term = .ok ({ r with lo := o }).term := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  cases alt <;> simp [Erlang.maps.«update/3», Term.mapPut, Term.equalExact_eq_decide, RM.entries, RM.stdEntries]

theorem rm_update_hi (r : RM) (o : Option VS) :
    Erlang.maps.«update/3» (.atom "max") (bterm o) r.term = .ok ({ r with hi := o }).term := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  cases alt <;> simp [Erlang.maps.«update/3», Term.mapPut, Term.equalExact_eq_decide, RM.entries, RM.stdEntries]

theorem rm_struct (r : RM) :
    Term.mapLookup r.entries (.atom "__struct__") = some (.atom "Elixir.HexSolver.Constraints.Range") := by
  rw [rm_lookup]; rfl

/-- A range struct equals, by `==`, its fields in the key order of a struct built with all four. -/
theorem rm_std_eq (r : RM) : Term.compare (Term.fuel r.term r.std) r.term r.std = .eq := by
  apply Term.map_compare_eq_of_lookup
  intro k
  rw [rm_lookup]
  cases Term.mapLookup r.stdEntries k with
  | none => exact Option.Rel.none
  | some x => exact Option.Rel.some (Term.compare_self _)

macro_rules
  | `(tactic| hs_maps) => `(tactic| (
    (try simp only [HexSolverLaws.rm_keys] at *)
    simp only [Term.getMapKeys, List.mapM_cons, List.mapM_nil, HexSolverLaws.rm_find,
      List.find?_cons, Term.equalExact_eq_decide, Term.compareExact_atoms, Std.LawfulEqOrd.compare_eq_iff_eq,
      String.reduceEq, decide_true, decide_false, Option.map_some, Option.bind_some, Option.getD_some,
      pure, Except.pure, bind, Except.bind, Option.pure_def, Option.bind_eq_bind, Lynx.Except.withNext_eq] at *))

def lowOK (lo : Option VS) (il : Bool) (v : VS) : Bool :=
  match lo with
  | none => true
  | some l => match vc l v with
    | .lt => true
    | .eq => il
    | .gt => false

def highOK (hi : Option VS) (ih : Bool) (v : VS) : Bool :=
  match hi with
  | none => true
  | some h => match vc v h with
    | .lt => true
    | .eq => ih
    | .gt => false

def allowsR (r : RM) (v : VS) : Bool := lowOK r.lo r.il v && highOK r.hi r.ih v

inductive CM where
  | empty
  | ver (v : VS)
  | range (r : RM)
  | any

@[reducible] def CM.term : CM → Term
  | .empty => .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Empty")]
  | .ver v => v.term
  | .range r => r.term
  | .any => .map [(.atom "__struct__", .atom "Elixir.HexSolver.Constraints.Range"),
      (.atom "include_max", .atom "false"), (.atom "include_min", .atom "false"),
      (.atom "max", .atom "nil"), (.atom "min", .atom "nil")]

def allowsC (c : CM) (v : VS) : Bool :=
  match c with
  | .empty => false
  | .ver w => vc w v == .eq
  | .range r => allowsR r v
  | .any => true

/-! ### `Range.normalize/1` -/

/-- An identifier is a binary. -/
def isBin : Term → Bool
  | .bitstring _ 0 _ => true
  | _ => false

/-- The pre-release of the version ends in a binary, `string_pre?/1`. -/
def strPre (v : VS) : Bool :=
  match v.2.2.2.properList?.bind List.getLast? with
  | some x => isBin x
  | none => false

/-- `minimum_version?/1`: the version is `0.0.0-0`. -/
def isMinV (v : VS) : Bool :=
  decide (v.1 = 0) && decide (v.2.1 = 0) && decide (v.2.2.1 = 0) &&
    match v.2.2.2.properList? with
    | some [x] => isZero x
    | _ => false

/-- `named_predecessor/1`. -/
def namedPred (v : VS) : Option VS :=
  match predV v with
  | some p => if strPre p then none else some p
  | none => none

/-- `normalize_min/2`. -/
def normLo : Option VS → Bool → Option VS × Bool
  | none, _ => (none, false)
  | some m, false => if strPre m then (some (nextV m), true) else (some m, false)
  | some m, true =>
    if isMinV m then (none, false) else
    match namedPred m with
    | some p => (some p, false)
    | none => (some m, true)

/-- `normalize_max/2`, `none` for `:empty`. -/
def normHi : Option VS → Bool → Option (Option VS × Bool)
  | none, _ => some (none, false)
  | some m, true => if strPre m then some (some (nextV m), false) else some (some m, true)
  | some m, false =>
    if isMinV m then none else
    match namedPred m with
    | some p => some (some p, true)
    | none => some (some m, false)

/-- `Range.predecessor(max) == min`. -/
def predEq (b a : VS) : Bool :=
  match predV b with
  | some p => vc p a == .eq
  | none => false

/-- `collapse/4`. -/
def collapseM (mn mx : Option VS) (imn imx : Bool) : CM :=
  match mn, mx, imn, imx with
  | none, some x, false, true => if isMinV x then .ver x else .range ⟨none, some x, false, true, true⟩
  | none, none, false, true => .range ⟨none, none, false, true, true⟩
  | some a, some b, imn, imx =>
    match vc a b with
    | .gt => .empty
    | .eq => if imn && imx then .ver b else .empty
    | .lt =>
      if !predEq b a then .range ⟨some a, some b, imn, imx, false⟩
      else if !imn && imx then .ver b
      else if imn && !imx then .ver a
      else .range ⟨some a, some b, imn, imx, false⟩
  | mn, mx, imn, imx => .range ⟨mn, mx, imn, imx, false⟩

/-- The model of `Range.normalize/1` on a range. -/
def normR (r : RM) : CM :=
  match normHi r.hi r.ih with
  | none => .empty
  | some (mx, imx) => collapseM (normLo r.lo r.il).1 mx (normLo r.lo r.il).2 imx

/-! ### Order lemmas -/

theorem vc_swap (a b : VS) : vc a b = (vc b a).swap := tcmp_swap _ _

theorem vc_refl (a : VS) : vc a a = .eq := tcmp_self _

theorem vc_le_trans {a b c : VS} (h1 : vc a b ≠ .gt) (h2 : vc b c ≠ .gt) : vc a c ≠ .gt := by
  have := tcmp_trans a.key b.key c.key (by revert h1; unfold vc; cases tcmp a.key b.key <;> simp)
    (by revert h2; unfold vc; cases tcmp b.key c.key <;> simp)
  unfold vc; revert this; cases tcmp a.key c.key <;> simp

theorem vc_lt_le {a b c : VS} (h1 : vc a b = .lt) (h2 : vc b c ≠ .gt) : vc a c = .lt := by
  have ac := vc_le_trans (a := a) (b := b) (c := c) (by simp [h1]) h2
  cases h : vc a c
  · rfl
  · have ca : vc c a ≠ .gt := by rw [vc_swap, h]; simp
    have ba := vc_le_trans h2 ca
    rw [vc_swap, h1] at ba; simp at ba
  · exact absurd h ac

theorem vc_le_lt {a b c : VS} (h1 : vc a b ≠ .gt) (h2 : vc b c = .lt) : vc a c = .lt := by
  have ac := vc_le_trans (a := a) (b := b) (c := c) h1 (by simp [h2])
  cases h : vc a c
  · rfl
  · have ca : vc c a ≠ .gt := by rw [vc_swap, h]; simp
    have cb := vc_le_trans ca h1
    rw [vc_swap, h2] at cb; simp at cb
  · exact absurd h ac

theorem vc_lt_trans' {a b c : VS} (h1 : vc a b = .lt) (h2 : vc b c = .lt) : vc a c = .lt :=
  vc_lt_le h1 (by simp [h2])

theorem vc_eq_left {a b c : VS} (h : vc a b = .eq) : vc a c = vc b c := by
  have ba : vc b a = .eq := by rw [vc_swap, h]; rfl
  cases h1 : vc b c
  · exact vc_le_lt (by simp [h]) h1
  · have := Term.compare_eq_trans (a := a.key) (b := b.key) (c := c.key) h h1; exact this
  · have cb : vc c b = .lt := by rw [vc_swap, h1]; rfl
    have := vc_lt_le (c := a) cb (by simp [ba])
    rw [vc_swap, this]; rfl

theorem vc_eq_right {a b c : VS} (h : vc b c = .eq) : vc a b = vc a c := by
  rw [vc_swap a b, vc_swap a c, vc_eq_left h]

/-- A version is at least `nextV m` exactly when it is above `m`. -/
theorem next_iff (m v : VS) (hm : PreOK m.2.2.2) (hv : PreOK v.2.2.2) :
    vc (nextV m) v ≠ .gt ↔ vc m v = .lt :=
  ⟨fun h => vc_lt_le (next_lt m hm) h, next_least m v hm hv⟩

theorem vs_eq {a b : VS} (ha : PreOK a.2.2.2) (hb : PreOK b.2.2.2) (h : vc a b = .eq) : a = b := by
  obtain ⟨a1, a2, a3, p⟩ := a
  obtain ⟨b1, b2, b3, q⟩ := b
  simp only [vc, VS.key, key_eq_iff] at h
  obtain ⟨rfl, rfl, rfl, hpq⟩ := h
  simp only at ha hb
  rw [pre_eq ha hb hpq]

theorem isMinV_eq {v : VS} (h : isMinV v = true) : v = minV := by
  obtain ⟨a, b, c, p⟩ := v
  simp only [isMinV, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, hp⟩ := h
  split at hp
  · rename_i x hx
    rw [isZero_iff] at hp
    subst hp
    rw [list_of_properList hx]
    rfl
  · cases hp

/-- A missing bound, or a bound that is a valid version. -/
def bok : Option VS → Prop
  | none => True
  | some v => VOK v

/-- The bounds of a range are valid versions. -/
def RM.ok (r : RM) : Prop := bok r.lo ∧ bok r.hi

theorem lowOK_next (m v : VS) (hm : PreOK m.2.2.2) (hv : PreOK v.2.2.2) :
    lowOK (some (nextV m)) true v = lowOK (some m) false v := by
  have := next_iff m v hm hv
  simp only [lowOK]
  revert this
  cases vc (nextV m) v <;> cases vc m v <;> simp

theorem highOK_next (m v : VS) (hm : PreOK m.2.2.2) (hv : PreOK v.2.2.2) :
    highOK (some (nextV m)) false v = highOK (some m) true v := by
  have := next_iff m v hm hv
  simp only [highOK]
  rw [vc_swap v, vc_swap v]
  revert this
  cases vc (nextV m) v <;> cases vc m v <;> simp [Ordering.swap]

theorem namedPred_next {m p : VS} (h : namedPred m = some p) : nextV p = m ∧ strPre p = false := by
  unfold namedPred at h
  split at h
  · rename_i q hq
    split at h
    · cases h
    · rename_i hs; cases h; exact ⟨next_pred hq, by simpa using hs⟩
  · cases h

theorem namedPred_ok {m p : VS} (hm : VOK m) (h : namedPred m = some p) : VOK p := by
  unfold namedPred at h
  split at h
  · rename_i q hq
    split at h
    · cases h
    · cases h; exact pred_ok hm hq
  · cases h

theorem normLo_ok (lo : Option VS) (il : Bool) (hb : bok lo) :
    bok (normLo lo il).1 ∧ ∀ v, VOK v → lowOK (normLo lo il).1 (normLo lo il).2 v = lowOK lo il v := by
  cases lo with
  | none => exact ⟨trivial, fun v _ => rfl⟩
  | some m =>
    have hm : VOK m := hb
    cases il with
    | false =>
      simp only [normLo]
      split
      · exact ⟨nextV_ok hm, fun v hv => lowOK_next m v hm.2.2.2 hv.2.2.2⟩
      · exact ⟨hm, fun v _ => rfl⟩
    | true =>
      simp only [normLo]
      split
      · rename_i hmin
        have := isMinV_eq hmin
        subst this
        refine ⟨trivial, fun v hv => ?_⟩
        have := min_least v hv
        simp only [lowOK]
        revert this; cases vc minV v <;> simp
      · split
        · rename_i p hp
          obtain ⟨e, -⟩ := namedPred_next hp
          have pv := namedPred_ok hm hp
          refine ⟨pv, fun v hv => ?_⟩
          rw [← lowOK_next p v pv.2.2.2 hv.2.2.2, e]
        · exact ⟨hm, fun v _ => rfl⟩

theorem normHi_none (hi : Option VS) (ih : Bool) (hb : bok hi) (h : normHi hi ih = none) :
    ∀ v, VOK v → highOK hi ih v = false := by
  cases hi with
  | none => cases h
  | some m =>
    cases ih with
    | true => simp only [normHi] at h; split at h <;> cases h
    | false =>
      simp only [normHi] at h
      split at h
      · rename_i hmin
        have := isMinV_eq hmin
        subst this
        intro v hv
        have := min_least v hv
        simp only [highOK]
        rw [vc_swap]
        revert this; cases vc minV v <;> simp [Ordering.swap]
      · split at h <;> cases h

theorem normHi_some (hi : Option VS) (ih : Bool) (hb : bok hi) (x : Option VS) (i : Bool)
    (h : normHi hi ih = some (x, i)) : bok x ∧ ∀ v, VOK v → highOK x i v = highOK hi ih v := by
  cases hi with
  | none => cases h; exact ⟨trivial, fun v _ => rfl⟩
  | some m =>
    have hm : VOK m := hb
    cases ih with
    | true =>
      simp only [normHi] at h
      split at h <;> cases h
      · exact ⟨nextV_ok hm, fun v hv => highOK_next m v hm.2.2.2 hv.2.2.2⟩
      · exact ⟨hm, fun v _ => rfl⟩
    | false =>
      simp only [normHi] at h
      split at h
      · cases h
      · split at h
        · rename_i p hp
          cases h
          obtain ⟨e, -⟩ := namedPred_next hp
          have pv := namedPred_ok hm hp
          refine ⟨pv, fun v hv => ?_⟩
          rw [← e, highOK_next p v pv.2.2.2 hv.2.2.2]
        · cases h; exact ⟨hm, fun v _ => rfl⟩

theorem predEq_iff {a b : VS} (ha : VOK a) (hb : VOK b) : predEq b a = true ↔ nextV a = b := by
  unfold predEq
  constructor
  · intro h
    split at h
    · rename_i p hp
      have e := vs_eq (pred_ok hb hp).2.2.2 ha.2.2.2 (by simpa using h)
      subst e
      exact next_pred hp
    · cases h
  · rintro rfl
    rw [pred_next a ha]
    simp [vc_refl]

theorem collapse_ss (a b : VS) (imn imx : Bool) (ha : VOK a) (hb : VOK b) (v : VS) (hv : VOK v) :
    allowsC (collapseM (some a) (some b) imn imx) v = (lowOK (some a) imn v && highOK (some b) imx v) := by
  simp only [collapseM, lowOK, highOK]
  cases hab : vc a b with
  | gt =>
    simp only [allowsC]
    cases h1 : vc a v <;> cases h2 : vc v b <;> simp
    all_goals first
      | (have := vc_lt_le (c := b) h1 (by simp [h2]); rw [hab] at this; cases this)
      | (have := vc_le_lt (a := a) (by simp [h1]) h2; rw [hab] at this; cases this)
      | (have := Term.compare_eq_trans (a := a.key) (b := v.key) (c := b.key) h1 h2
         change vc a b = .eq at this; rw [hab] at this; cases this)
  | eq =>
    simp only
    have e := vs_eq ha.2.2.2 hb.2.2.2 hab
    subst e
    have av := vc_swap v a
    split
    · rename_i hi
      simp only [Bool.and_eq_true] at hi
      simp only [allowsC, hi.1, hi.2, av]
      cases vc a v <;> rfl
    · rename_i hi
      simp only [allowsC, av]
      cases imn <;> cases imx <;> simp at hi <;> cases vc a v <;> rfl
  | lt =>
    simp only
    split
    · rfl
    · rename_i hp
      simp only [Bool.not_eq_true', Bool.not_eq_false] at hp
      have e := (predEq_iff ha hb).mp hp
      subst e
      have ni := next_iff a v ha.2.2.2 hv.2.2.2
      have vn := vc_swap v (nextV a)
      have av := vc_swap v a
      split
      · rename_i hi
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
        obtain ⟨rfl, rfl⟩ := hi
        simp only [allowsC, vn]
        revert ni
        cases vc (nextV a) v <;> cases vc a v <;> simp [Ordering.swap]
      · split
        · rename_i _ hi
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at hi
          obtain ⟨rfl, rfl⟩ := hi
          simp only [allowsC, vn]
          revert ni
          cases h1 : vc (nextV a) v <;> cases h2 : vc a v <;> simp [Ordering.swap]
        · rfl

theorem collapse_allows (mn mx : Option VS) (imn imx : Bool) (hn : bok mn) (hx : bok mx) (v : VS)
    (hv : VOK v) : allowsC (collapseM mn mx imn imx) v = (lowOK mn imn v && highOK mx imx v) := by
  cases mn with
  | some a =>
    cases mx with
    | some b => exact collapse_ss a b imn imx hn hx v hv
    | none => rfl
  | none =>
    cases mx with
    | none => cases imn <;> cases imx <;> rfl
    | some x =>
      cases imn <;> cases imx <;> try rfl
      simp only [collapseM]
      split
      · rename_i hmin
        have := isMinV_eq hmin
        subst this
        have := min_least v hv
        simp only [allowsC, lowOK, highOK, Bool.true_and]
        rw [vc_swap v]
        revert this; cases vc minV v <;> simp [Ordering.swap]
      · rfl

theorem allows_normR (r : RM) (hl : bok r.lo) (hh : bok r.hi) (v : VS) (hv : VOK v) :
    allowsC (normR r) v = allowsR r v := by
  unfold normR allowsR
  split
  · rename_i h
    rw [normHi_none r.hi r.ih hh h v hv]
    simp [allowsC]
  · rename_i mx imx h
    obtain ⟨bx, hx⟩ := normHi_some r.hi r.ih hh mx imx h
    obtain ⟨bn, hn⟩ := normLo_ok r.lo r.il hl
    rw [collapse_allows _ _ _ _ bn bx v hv, hn v hv, hx v hv]

/-! ### Code of `Range.normalize/1` -/

theorem gt_int (a b : Int) : Erlang.erlang.«>/2» (.integer a) (.integer b) = .ok (boolT (decide (b < a))) := by
  simp only [Erlang.erlang.«>/2», Term.compare_integers]
  by_cases h : b < a
  · simp [h, Int.compare_eq_gt.mpr h]
  · have : compare a b ≠ .gt := by rw [Ne, Int.compare_eq_gt]; exact h
    simp [h]
    revert this; cases compare a b <;> simp

theorem update_pre (a b c : Int) (p q : Term) :
    Erlang.maps.«update/3» (.atom "pre") q (ver a b c p) = .ok (ver a b c q) := by
  simp [Erlang.maps.«update/3», Term.mapPut, Term.equalExact_eq_decide, Term.compareExact_atoms]

theorem update_patch (a b c d : Int) (p : Term) :
    Erlang.maps.«update/3» (.atom "patch") (.integer d) (ver a b c p) = .ok (ver a b d p) := by
  simp [Erlang.maps.«update/3», Term.mapPut, Term.equalExact_eq_decide, Term.compareExact_atoms]

theorem pre_mem : ∀ {l : List Term}, PreOK (Term.list l) → ∀ t ∈ l,
    (∃ n, t = .integer n) ∨ (∃ b v, t = .bitstring b 0 v)
  | [], _, t, ht => by simp at ht
  | x :: xs, h, t, ht => by
    cases h with
    | int n _ hr =>
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .inl ⟨n, rfl⟩
      · exact pre_mem hr t ht
    | bin b v hr =>
      rcases List.mem_cons.mp ht with rfl | ht
      · exact .inr ⟨b, v, rfl⟩
      · exact pre_mem hr t ht

theorem predV_snoc (a b c : Int) (x : Term) (init : List Term) (last : Term) :
    predV (a, b, c, Term.list ((x :: init) ++ [last])) =
      if isZero last then some (a, b, c, Term.list (x :: init)) else none := by
  simp only [predV, Term.properList?_list]
  split
  · rename_i z hz
    have := congrArg List.length (Option.some.inj hz); simp at this
  · rename_i l _ hl
    cases hl
    rw [List.getLast?_concat, List.dropLast_concat]
    have : 2 ≤ ((x :: init) ++ [last]).length := by simp
    simp only [this, decide_true, Bool.true_and, Option.map_some, beq_iff_eq, Option.some.injEq]
  · rename_i hl; cases hl

open Elixir.HexSolver.Constraints in
theorem predecessor_code (D : Dispatcher) (v : VS) (hv : PreOK v.2.2.2) :
    Range.«predecessor/1» D v.term = .ok (bterm (predV v)) := by
  obtain ⟨a, b, c, p⟩ := v
  simp only at hv
  obtain ⟨l, rfl⟩ := pre_list hv
  simp only [Range.«predecessor/1»]
  hs_maps
  match l, hv with
  | [], _ => simp [predV, Term.properList?]
  | [x], hx =>
    cases hx with
    | int n hn _ =>
      by_cases h0 : n = 0
      · subst h0
        simp only [gt_int]
        by_cases hc : 0 < c
        · simp [hc, predV, Term.properList?, isZero, Erlang.erlang.«is_map/1»,
            update_patch, update_pre]
        · simp [hc, predV, Term.properList?, isZero]
      · simp [h0, predV, Term.properList?, isZero]
    | bin bb vv _ => simp [predV, Term.properList?, isZero]
  | x :: y :: rest, hx =>
    obtain ⟨init, last, e⟩ : ∃ init last, y :: rest = init ++ [last] := by
      rcases List.eq_nil_or_concat (y :: rest) with h | ⟨init, last, h⟩
      · cases h
      · exact ⟨init, last, by rw [h, List.concat_eq_append]⟩
    have e' : x :: y :: rest = (x :: init) ++ [last] := by rw [e]; rfl
    have hl := pre_mem hx last (by rw [e']; simp)
    simp only
    rw [show Term.cons x (Term.cons y (Term.list rest)) = Term.list ((x :: init) ++ [last]) by rw [← e'],
      split_last]
    simp only [e']
    rw [predV_snoc]
    rcases hl with ⟨n, rfl⟩ | ⟨bb, vv, rfl⟩
    · by_cases h0 : n = 0
      · subst h0
        simp [isZero, Erlang.erlang.«is_map/1», update_pre]
      · simp [isZero, h0]
    · simp [isZero]

theorem last2_list : ∀ (l : List Term) (d : Term),
    Elixir.List.«last/2» (Term.list l) d = .ok (l.getLast?.getD d)
  | [], _ => rfl
  | [_], _ => rfl
  | [_, _], _ => rfl
  | x :: y :: z :: zs, d => by
    have ih := last2_list (z :: zs) d
    have step : Elixir.List.«last/2» (Term.list (x :: y :: z :: zs)) d =
        Elixir.List.«last/2» (Term.list (z :: zs)) d := rfl
    rw [step, ih]
    simp

theorem last_list (l : List Term) :
    Elixir.List.«last/1» (Term.list l) = .ok (l.getLast?.getD (.atom "nil")) := by
  match l with
  | [] => rfl
  | [_] => rfl
  | x :: y :: rest =>
    show Elixir.List.«last/1» (.cons x (Term.list (y :: rest))) = _
    rw [Elixir.List.«last/1», last2_list]
    · simp
    · intro h; cases h

open Elixir.HexSolver.Constraints in
theorem string_pre_code (v : VS) (hv : PreOK v.2.2.2) :
    Range.«string_pre?/1» v.term = .ok (boolT (strPre v)) := by
  obtain ⟨a, b, c, p⟩ := v
  simp only at hv
  obtain ⟨l, rfl⟩ := pre_list hv
  simp only [Range.«string_pre?/1»]
  hs_maps
  simp only [last_list, strPre, Term.properList?_list, Option.bind_some]
  cases h : l.getLast? with
  | none => rfl
  | some x =>
    have := pre_mem hv x (List.mem_of_getLast? h)
    rcases this with ⟨n, rfl⟩ | ⟨bb, vv, rfl⟩ <;> rfl

theorem app_list (l m : List Term) : Erlang.erlang.«++/2» (Term.list l) (Term.list m) = .ok (Term.list (l ++ m)) := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [Erlang.erlang.«++/2», ih]

open Elixir.HexSolver.Constraints in
theorem successor_code (v : VS) (hv : PreOK v.2.2.2) (ne : v.2.2.2 ≠ .nil) :
    Range.«successor/1» v.term = .ok (nextV v).term := by
  obtain ⟨a, b, c, p⟩ := v
  simp only at hv ne
  obtain ⟨l, rfl⟩ := pre_list hv
  cases l with
  | nil => exact absurd rfl ne
  | cons x xs =>
    simp only [Range.«successor/1»]
    hs_maps
    have := app_list (x :: xs) [.integer 0]
    simp only [this, Erlang.erlang.«is_map/1», update_pre, Lynx.Except.guard_ok]
    show _ = Except.ok (VS.term (nextV (a, b, c, Term.cons x (Term.list xs))))
    rw [nextV_cons, ← Term.list_cons, snoc0_list]
    rfl

open Elixir.HexSolver.Constraints in
theorem minimum_code (v : VS) (hv : PreOK v.2.2.2) :
    Range.«minimum_version?/1» v.term = .ok (boolT (isMinV v)) := by
  obtain ⟨a, b, c, p⟩ := v
  simp only at hv
  obtain ⟨l, rfl⟩ := pre_list hv
  simp only [Range.«minimum_version?/1»]
  hs_maps
  simp only [isMinV, Term.properList?_list]
  by_cases h1 : a = 0 <;> by_cases h2 : b = 0 <;> by_cases h3 : c = 0
  all_goals try (simp [h1, h2, h3]; done)
  subst h1 h2 h3
  match l, hv with
  | [], _ => rfl
  | [x], hx =>
    cases hx with
    | int n _ _ => by_cases h0 : n = 0 <;> simp [h0, isZero]
    | bin _ _ _ => simp [isZero]
  | _ :: _ :: _, _ => simp

theorem ver_ne_atom (v : VS) (s : String) : Erlang.erlang.«/=/2» v.term (.atom s) = .ok Term.true := by
  simp [Erlang.erlang.«/=/2»]
  try (rw [Term.compare_step]; simp [Term.Compare.compareStep])

theorem ver_member (v : VS) : Term.isMember v.term [.atom "false", .atom "nil"] = Term.false := by
  simp [Term.isMember]

theorem bterm_member (o : Option VS) :
    Term.isMember (bterm o) [.atom "false", .atom "nil"] = boolT o.isNone := by
  cases o with
  | none => simp [Term.isMember]
  | some v => simp only [bterm, ver_member]; rfl

open Elixir.HexSolver.Constraints in
theorem named_pred_code (D : Dispatcher) (v : VS) (hv : VOK v) :
    Range.«named_predecessor/1» D v.term = .ok (bterm (namedPred v)) := by
  simp only [Range.«named_predecessor/1», predecessor_code D v hv.2.2.2, bind, Except.bind, bterm_member]
  unfold namedPred
  cases h : predV v with
  | none => simp
  | some p =>
    have pv := pred_ok hv h
    simp only [bterm, Option.isNone_some, string_pre_code p pv.2.2.2, not_boolT]
    cases strPre p <;> simp

@[simp] theorem guard_ok_boolT {α} (x : Bool) (body next : Unit → Except Exception α) :
    Except.guard (.ok (boolT x)) body next = if x then body () else next () := by
  cases x <;> rfl

theorem strPre_ne {v : VS} (h : strPre v = true) : v.2.2.2 ≠ .nil := by
  intro e
  simp [strPre, e, Term.properList?] at h

@[simp] theorem boolT_ne_nil (x : Bool) : Erlang.erlang.«/=/2» (boolT x) (.atom "nil") = .ok Term.true := by
  cases x <;> simp [Erlang.erlang.«/=/2»]

@[simp] theorem boolT_ne_false (x : Bool) : Erlang.erlang.«/=/2» (boolT x) (.atom "false") = .ok (boolT x) := by
  cases x <;> simp [Erlang.erlang.«/=/2»]

theorem bterm_ne_nil (o : Option VS) : Erlang.erlang.«/=/2» (bterm o) (.atom "nil") = .ok (boolT o.isSome) := by
  cases o with
  | none => simp [Erlang.erlang.«/=/2»]
  | some v => simp only [bterm, ver_ne_atom]; rfl

theorem bterm_ne_false (o : Option VS) : Erlang.erlang.«/=/2» (bterm o) (.atom "false") = .ok Term.true := by
  cases o with
  | none => simp [Erlang.erlang.«/=/2»]
  | some v => simp only [bterm, ver_ne_atom]

open Elixir.HexSolver.Constraints in
theorem normalize_min_code (D : Dispatcher) (lo : Option VS) (il : Bool) (hb : bok lo) :
    Range.«normalize_min/2» D (bterm lo) (boolT il) =
      .ok (.tuple #[bterm (normLo lo il).1, boolT (normLo lo il).2]) := by
  cases lo with
  | none => cases il <;> rfl
  | some m =>
    have hm : VOK m := hb
    cases il with
    | false =>
      simp only [Range.«normalize_min/2», bterm, string_pre_code m hm.2.2.2, bind, Except.bind, guard_boolT,
        normLo]
      cases hs : strPre m
      · rfl
      · simp only [ite_true, successor_code m hm.2.2.2 (strPre_ne hs)]
        rfl
    | true =>
      simp only [Range.«normalize_min/2», bterm, minimum_code m hm.2.2.2, bind, Except.bind, boolT_ne_nil,
        boolT_ne_false, Term.«true», andAlso_true, guard_ok_boolT, normLo, named_pred_code D m hm,
        bterm_ne_nil, bterm_ne_false]
      cases isMinV m
      · simp only [Bool.false_eq_true, ite_false]
        cases namedPred m <;> rfl
      · rfl

/-- The result of `normalize_max/2`. -/
def hiTerm : Option (Option VS × Bool) → Term
  | none => .atom "empty"
  | some (x, i) => .tuple #[bterm x, boolT i]

open Elixir.HexSolver.Constraints in
theorem normalize_max_code (D : Dispatcher) (hi : Option VS) (ih : Bool) (hb : bok hi) :
    Range.«normalize_max/2» D (bterm hi) (boolT ih) = .ok (hiTerm (normHi hi ih)) := by
  cases hi with
  | none => cases ih <;> rfl
  | some m =>
    have hm : VOK m := hb
    cases ih with
    | true =>
      simp only [Range.«normalize_max/2», bterm, string_pre_code m hm.2.2.2, bind, Except.bind, guard_boolT,
        normHi]
      cases hs : strPre m
      · rfl
      · simp only [ite_true, successor_code m hm.2.2.2 (strPre_ne hs)]
        rfl
    | false =>
      simp only [Range.«normalize_max/2», bterm, minimum_code m hm.2.2.2, bind, Except.bind, boolT_ne_nil,
        boolT_ne_false, Term.«true», andAlso_true, guard_ok_boolT, normHi, named_pred_code D m hm,
        bterm_ne_nil, bterm_ne_false]
      cases isMinV m
      · simp only [Bool.false_eq_true, ite_false]
        cases namedPred m <;> rfl
      · rfl

theorem elixir_compare (v x : VS) : Elixir.Version.«compare/2» v.term x.term = .ok (ordAtom (vc v x)) := by
  obtain ⟨a, b, c, p⟩ := v
  obtain ⟨a', b', c', p'⟩ := x
  exact version_compare a b c p a' b' c' p'

theorem ne_of_eq {x y : Term} {b : Bool} (h : Erlang.erlang.«==/2» x y = .ok (boolT b)) :
    Erlang.erlang.«/=/2» x y = .ok (boolT !b) := by
  simp only [Erlang.erlang.«==/2», Erlang.erlang.«/=/2», Except.ok.injEq] at h ⊢
  revert h; split <;> cases b <;> simp

theorem ver_eq_ver (a b : VS) : Erlang.erlang.«==/2» a.term b.term = .ok (boolT (vc a b == .eq)) := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  obtain ⟨b1, b2, b3, b4⟩ := b
  rw [VS.term, VS.term, version_eq]
  simp only [vc, VS.key]
  by_cases e : tcmp (key a1 a2 a3 a4) (key b1 b2 b3 b4) = .eq
  · simp [e]
  · have f : (tcmp (key a1 a2 a3 a4) (key b1 b2 b3 b4) == .eq) = false := by simpa using e
    simp [e, f]

theorem ver_ne_ver (a b : VS) : Erlang.erlang.«/=/2» a.term b.term = .ok (boolT !(vc a b == .eq)) :=
  ne_of_eq (ver_eq_ver a b)

theorem nil_ne_ver (a : VS) : Erlang.erlang.«/=/2» (.atom "nil") a.term = .ok Term.true := by
  obtain ⟨a1, a2, a3, a4⟩ := a
  simp [Erlang.erlang.«/=/2»]
  try (rw [Term.compare_step]; simp [Term.Compare.compareStep])

open Elixir.HexSolver.Constraints in
theorem collapse_code (D : Dispatcher) (mn mx : Option VS) (imn imx : Bool) (hn : bok mn) (hx : bok mx) :
    Range.«collapse/4» D (bterm mn) (bterm mx) (boolT imn) (boolT imx) = .ok (collapseM mn mx imn imx).term := by
  cases mn with
  | none =>
    cases mx with
    | none => cases imn <;> cases imx <;> rfl
    | some x =>
      have hx' : VOK x := hx
      cases imn <;> cases imx
      case false.true =>
        simp only [Range.«collapse/4», bterm, minimum_code x hx'.2.2.2, bind, Except.bind, guard_boolT,
          collapseM]
        cases isMinV x <;> rfl
      all_goals
        simp only [Range.«collapse/4», bterm, Erlang.erlang.«==/2»]
        simp [collapseM]
  | some a =>
    have ha : VOK a := hn
    cases mx with
    | none =>
      cases imn <;> cases imx <;>
        simp only [Range.«collapse/4», bterm] <;> simp [Erlang.erlang.«==/2», collapseM] <;>
        (try (rw [Term.compare_step]; simp [Term.Compare.compareStep]))
    | some b =>
      have hb : VOK b := hx
      have ne1 : Erlang.erlang.«==/2» a.term (.atom "nil") = .ok Term.false := by
        obtain ⟨a1, a2, a3, a4⟩ := a; exact ver_eq_nil a1 a2 a3 a4
      have ne2 : Erlang.erlang.«==/2» b.term (.atom "nil") = .ok Term.false := by
        obtain ⟨b1, b2, b3, b4⟩ := b; exact ver_eq_nil b1 b2 b3 b4
      have pe : Erlang.erlang.«/=/2» (bterm (predV b)) a.term = .ok (boolT !(predEq b a)) := by
        unfold predEq
        cases predV b with
        | none => exact nil_ne_ver a
        | some p => exact ver_ne_ver p a
      cases imn <;> cases imx <;>
      · simp only [Range.«collapse/4», bterm, ne1, ne2, Term.«false», orElse_false, elixir_compare, bind,
          Except.bind, collapseM]
        cases vc a b <;> simp only [ordAtom]
        · rw [predecessor_code D b hb.2.2.2]
          simp only [pe]
          cases predEq b a <;> simp [-Lynx.Except.guard_eq, Erlang.erlang.«not/1», Erlang.erlang.«/=/2»]
        · rfl
        · rfl

open Elixir.HexSolver.Constraints in
theorem normalize_code (D : Dispatcher) (r : RM) (hl : bok r.lo) (hh : bok r.hi) :
    Range.«normalize/1» D r.term = .ok (normR r).term := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  simp only [Range.«normalize/1»]
  hs_maps
  simp only [normalize_min_code D lo il hl, normalize_max_code D hi ih hh, normR]
  cases h : normHi hi ih with
  | none => rfl
  | some p =>
    obtain ⟨mx, imx⟩ := p
    exact collapse_code D _ _ _ _ (normLo_ok lo il hl).1 (normHi_some hi ih hh mx imx h).1

/-! ### The canonical form -/

/-- The model is a range. -/
def CM.isRange : CM → Bool
  | .range _ => true
  | _ => false

/-- A range in the canonical form of `normalize/1`: it keeps the bounds, and
does not collapse to a version or to empty. -/
def CanonR (r : RM) : Prop :=
  normLo r.lo r.il = (r.lo, r.il) ∧ normHi r.hi r.ih = some (r.hi, r.ih) ∧
    (collapseM r.lo r.hi r.il r.ih).isRange = true

theorem collapse_range {mn mx : Option VS} {imn imx : Bool} {x : RM} (h : collapseM mn mx imn imx = .range x) :
    x.lo = mn ∧ x.hi = mx ∧ x.il = imn ∧ x.ih = imx := by
  unfold collapseM at h
  repeat' split at h
  all_goals (cases h; try exact ⟨rfl, rfl, rfl, rfl⟩)

theorem isMinV_next (m : VS) (hm : VOK m) : isMinV (nextV m) = false := by
  obtain ⟨a, b, c, p⟩ := m
  obtain ⟨-, -, hc, hp⟩ := hm
  simp only at hc hp
  cases hp with
  | nil =>
    rw [nextV_nil]
    have : c + 1 ≠ 0 := by omega
    simp [isMinV, this]
  | int n hn ht =>
    obtain ⟨l, rfl⟩ := pre_list ht
    rw [nextV_cons, show snoc0 (Term.cons (.integer n) (Term.list l)) = Term.list ((.integer n :: l) ++ [.integer 0])
      from snoc0_list (.integer n :: l)]
    simp only [isMinV]
    rw [Term.properList?_list]
    cases l <;> simp
  | bin x y ht =>
    obtain ⟨l, rfl⟩ := pre_list ht
    rw [nextV_cons, show snoc0 (Term.cons (.bitstring x 0 y) (Term.list l)) =
      Term.list ((.bitstring x 0 y :: l) ++ [.integer 0]) from snoc0_list (.bitstring x 0 y :: l)]
    simp only [isMinV]
    rw [Term.properList?_list]
    cases l <;> simp

theorem namedPred_next_strPre (m : VS) (hm : VOK m) (hs : strPre m = true) : namedPred (nextV m) = none := by
  simp [namedPred, pred_next m hm, hs]

theorem normLo_idem (lo : Option VS) (il : Bool) (hb : bok lo) :
    normLo (normLo lo il).1 (normLo lo il).2 = normLo lo il := by
  cases lo with
  | none => cases il <;> rfl
  | some m =>
    have hm : VOK m := hb
    cases il with
    | false =>
      simp only [normLo]
      cases hs : strPre m
      · simp [hs]
      · simp [isMinV_next m hm, namedPred_next_strPre m hm hs]
    | true =>
      simp only [normLo]
      cases hmin : isMinV m
      · simp only [Bool.false_eq_true, ite_false]
        cases hp : namedPred m with
        | none => simp [hmin, hp]
        | some p => simp [(namedPred_next hp).2]
      · rfl

theorem normHi_idem (hi : Option VS) (ih : Bool) (hb : bok hi) (x : Option VS) (i : Bool)
    (h : normHi hi ih = some (x, i)) : normHi x i = some (x, i) := by
  cases hi with
  | none => cases h; rfl
  | some m =>
    have hm : VOK m := hb
    cases ih with
    | true =>
      simp only [normHi] at h
      cases hs : strPre m <;> simp only [hs, Bool.false_eq_true, ite_false, ite_true, Option.some.injEq,
        Prod.mk.injEq] at h <;> obtain ⟨rfl, rfl⟩ := h
      · simp [normHi, hs]
      · simp [normHi, isMinV_next m hm, namedPred_next_strPre m hm hs]
    | false =>
      simp only [normHi] at h
      cases hmin : isMinV m <;> simp only [hmin, Bool.false_eq_true, ite_false, ite_true] at h
      · cases hp : namedPred m with
        | none => simp only [hp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h; simp [normHi, hmin, hp]
        | some p =>
          simp only [hp, Option.some.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
          simp [normHi, (namedPred_next hp).2]
      · cases h

theorem collapse_ne_any (mn mx : Option VS) (imn imx : Bool) : collapseM mn mx imn imx ≠ .any := by
  unfold collapseM
  repeat' split
  all_goals simp

theorem normR_ne_any (r : RM) : normR r ≠ .any := by
  unfold normR
  split
  · simp
  · exact collapse_ne_any _ _ _ _

/-- What `normalize/1` returns as a range is canonical. -/
theorem canon_normR (r : RM) (hr : r.ok) (x : RM) (h : normR r = .range x) : CanonR x ∧ x.ok := by
  unfold normR at h
  split at h
  · cases h
  · rename_i mx imx hh
    obtain ⟨e1, e2, e3, e4⟩ := collapse_range h
    obtain ⟨bn, -⟩ := normLo_ok r.lo r.il hr.1
    obtain ⟨bx, -⟩ := normHi_some r.hi r.ih hr.2 mx imx hh
    refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_⟩
    · rw [e1, e3]; exact normLo_idem r.lo r.il hr.1
    · rw [e2, e4]; exact normHi_idem r.hi r.ih hr.2 mx imx hh
    · rw [e1, e2, e3, e4, h]; rfl
    · rw [e1]; exact bn
    · rw [e2]; exact bx

/-- `normalize/1` keeps a canonical range. -/
theorem normR_canon (r : RM) (h : CanonR r) : ∃ alt, normR r = .range ⟨r.lo, r.hi, r.il, r.ih, alt⟩ := by
  obtain ⟨hl, hh, hc⟩ := h
  unfold normR
  rw [hh]
  simp only [hl]
  cases e : collapseM r.lo r.hi r.il r.ih with
  | range x =>
    obtain ⟨e1, e2, e3, e4⟩ := collapse_range e
    obtain ⟨lo, hi, il, ih, alt⟩ := x
    simp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    exact ⟨alt, rfl⟩
  | _ => rw [e] at hc; cases hc

/-- A range that `normalize/1` keeps a range allows two versions. -/
theorem range_of_two (r : RM) (hk : r.ok) (v w : VS) (hv : VOK v) (hw : VOK w) (lt : vc v w = .lt)
    (av : allowsR r v = true) (aw : allowsR r w = true) : (normR r).isRange = true := by
  have ev := allows_normR r hk.1 hk.2 v hv
  have ew := allows_normR r hk.1 hk.2 w hw
  cases h : normR r with
  | range _ => rfl
  | any => exact absurd h (normR_ne_any r)
  | empty => rw [h] at ev; simp [allowsC, av] at ev
  | ver x =>
    rw [h] at ev ew
    simp only [allowsC, av, aw, beq_iff_eq] at ev ew
    have vx : vc v x = .eq := by rw [vc_swap, ev]; rfl
    have := vc_eq_left (c := w) vx
    rw [this, ew] at lt
    cases lt

theorem strPre_next (m : VS) (hm : VOK m) : strPre (nextV m) = false := by
  obtain ⟨a, b, c, p⟩ := m
  obtain ⟨-, -, -, hp⟩ := hm
  simp only at hp
  cases hp with
  | nil => simp [nextV_nil, strPre, Term.properList?, isBin]
  | int n hn ht =>
    obtain ⟨l, rfl⟩ := pre_list ht
    rw [nextV_cons, show snoc0 (Term.cons (.integer n) (Term.list l)) = Term.list ((.integer n :: l) ++ [.integer 0])
      from snoc0_list (.integer n :: l)]
    simp only [strPre]
    rw [Term.properList?_list, Option.bind_some, List.getLast?_concat]
    rfl
  | bin x y ht =>
    obtain ⟨l, rfl⟩ := pre_list ht
    rw [nextV_cons, show snoc0 (Term.cons (.bitstring x 0 y) (Term.list l)) =
      Term.list ((.bitstring x 0 y :: l) ++ [.integer 0]) from snoc0_list (.bitstring x 0 y :: l)]
    simp only [strPre]
    rw [Term.properList?_list, Option.bind_some, List.getLast?_concat]
    rfl

theorem namedPred_of_next (m : VS) (hm : VOK m) (hs : strPre m = false) : namedPred (nextV m) = some m := by
  simp [namedPred, pred_next m hm, hs]

/-- An upper exclusive bound kept by `normalize/1` is not right after a version
whose pre-release doesn't end in a binary. -/
theorem hi_excl_next {m b : VS} (hm : VOK m) (hs : strPre m = false) (hb : normHi (some b) false = some (some b, false))
    (e : nextV m = b) : False := by
  subst e
  simp [normHi, isMinV_next m hm, namedPred_of_next m hm hs] at hb

theorem lt_of_le_ne {a b : VS} (ha : PreOK a.2.2.2) (hb : PreOK b.2.2.2) (h : vc a b ≠ .gt) (ne : a ≠ b) :
    vc a b = .lt := by
  cases e : vc a b
  · rfl
  · exact absurd (vs_eq ha hb e) ne
  · exact absurd e h

theorem highOK_incl {w b : VS} (h : vc w b ≠ .gt) : highOK (some b) true w = true := by
  simp only [highOK]; revert h; cases vc w b <;> simp

theorem highOK_excl {w b : VS} (h : vc w b = .lt) (i : Bool) : highOK (some b) i w = true := by
  simp only [highOK, h]

theorem lowOK_mono {lo : Option VS} {il : Bool} {v w : VS} (h : lowOK lo il v = true) (lt : vc v w = .lt) :
    lowOK lo il w = true := by
  cases lo with
  | none => rfl
  | some a =>
    simp only [lowOK] at h ⊢
    cases e : vc a v <;> simp only [e] at h
    · rw [vc_lt_le e (by simp [lt])]
    · rw [vc_eq_left e, lt]
    · cases h

theorem highOK_mono {hi : Option VS} {ih : Bool} {v w : VS} (h : highOK hi ih w = true) (lt : vc v w = .lt) :
    highOK hi ih v = true := by
  cases hi with
  | none => rfl
  | some b =>
    simp only [highOK] at h ⊢
    cases e : vc w b <;> simp only [e] at h
    · rw [vc_lt_le lt (by simp [e])]
    · rw [← vc_eq_right (a := v) e, lt]
    · cases h

/-- The smallest version a lower bound allows. -/
def loWit : Option VS → Bool → VS
  | none, _ => minV
  | some a, true => a
  | some a, false => nextV a

theorem loWit_ok (lo : Option VS) (il : Bool) (hb : bok lo) : VOK (loWit lo il) := by
  cases lo with
  | none => exact minV_ok
  | some a =>
    cases il
    · exact nextV_ok hb
    · exact hb

theorem loWit_low (lo : Option VS) (il : Bool) (hb : bok lo) : lowOK lo il (loWit lo il) = true := by
  cases lo with
  | none => rfl
  | some a =>
    have ha : VOK a := hb
    cases il
    · simp [loWit, lowOK, next_lt a ha.2.2.2]
    · simp [loWit, lowOK, vc_refl]

/-- A canonical range allows two versions. -/
theorem two_of_canon (r : RM) (hc : CanonR r) (hk : r.ok) :
    ∃ v w, VOK v ∧ VOK w ∧ vc v w = .lt ∧ allowsR r v = true ∧ allowsR r w = true := by
  obtain ⟨lo, hi, il, ih, alt⟩ := r
  obtain ⟨cl, ch, cc⟩ := hc
  obtain ⟨bl, bh⟩ := hk
  simp only at cl ch cc bl bh
  have w1k := loWit_ok lo il bl
  have w2k := nextV_ok w1k
  have lt12 := next_lt _ w1k.2.2.2
  have l1 := loWit_low lo il bl
  suffices h2 : highOK hi ih (nextV (loWit lo il)) = true by
    exact ⟨_, _, w1k, w2k, lt12, by simp [allowsR, l1, highOK_mono h2 lt12],
      by simp [allowsR, lowOK_mono l1 lt12, h2]⟩
  cases hi with
  | none => rfl
  | some b =>
    have hb : VOK b := bh
    cases lo with
    | none =>
      have : il = false := by simp [normLo] at cl; exact cl
      subst this
      have nb : b ≠ minV := by
        intro e; subst e
        cases ih
        · simp [normHi, show isMinV minV = true from rfl] at ch
        · simp [collapseM, show isMinV minV = true from rfl, CM.isRange] at cc
      have mb := lt_of_le_ne minV_ok.2.2.2 hb.2.2.2 (min_least b hb) nb.symm
      have nmb := next_least minV b minV_ok.2.2.2 hb.2.2.2 mb
      cases ih
      · apply highOK_excl
        apply lt_of_le_ne (nextV_ok minV_ok).2.2.2 hb.2.2.2 nmb
        exact fun e => hi_excl_next minV_ok rfl ch e
      · exact highOK_incl nmb
    | some a =>
      have ha : VOK a := bl
      cases il
      · -- `> a`: `a` has no binary at the end of its pre-release
        have sa : strPre a = false := by
          cases e : strPre a
          · rfl
          · simp [normLo, e] at cl
        simp only [loWit]
        have ab : vc a b = .lt := by
          cases e : vc a b
          · rfl
          · simp [collapseM, e, CM.isRange] at cc
          · simp [collapseM, e, CM.isRange] at cc
        have nab := next_least a b ha.2.2.2 hb.2.2.2 ab
        have nb : nextV a ≠ b := by
          intro e
          cases ih
          · exact hi_excl_next ha sa ch e
          · have : predEq b a = true := (predEq_iff ha hb).mpr e
            simp [collapseM, ab, this, CM.isRange] at cc
        have nlt := lt_of_le_ne (nextV_ok ha).2.2.2 hb.2.2.2 nab nb
        have nnb := next_least _ b (nextV_ok ha).2.2.2 hb.2.2.2 nlt
        cases ih
        · apply highOK_excl
          apply lt_of_le_ne (nextV_ok (nextV_ok ha)).2.2.2 hb.2.2.2 nnb
          exact fun e => hi_excl_next (nextV_ok ha) (strPre_next a ha) ch e
        · exact highOK_incl nnb
      · simp only [loWit]
        have ab : vc a b = .lt := by
          cases e : vc a b
          · rfl
          · cases ih <;> simp [collapseM, e, CM.isRange] at cc
          · simp [collapseM, e, CM.isRange] at cc
        have nab := next_least a b ha.2.2.2 hb.2.2.2 ab
        cases ih
        · apply highOK_excl
          apply lt_of_le_ne (nextV_ok ha).2.2.2 hb.2.2.2 nab
          intro e
          have : predEq b a = true := (predEq_iff ha hb).mpr e
          simp [collapseM, ab, this, CM.isRange] at cc
        · exact highOK_incl nab

/-- A range whose bounds `normalize/1` keeps and that allows two versions is canonical. -/
theorem canon_of_two (r : RM) (hk : r.ok) (cl : normLo r.lo r.il = (r.lo, r.il))
    (ch : normHi r.hi r.ih = some (r.hi, r.ih)) (v w : VS) (hv : VOK v) (hw : VOK w) (lt : vc v w = .lt)
    (av : allowsR r v = true) (aw : allowsR r w = true) : CanonR r := by
  refine ⟨cl, ch, ?_⟩
  have := range_of_two r hk v w hv hw lt av aw
  unfold normR at this
  rw [ch] at this
  simp only [cl] at this
  exact this

theorem collapse_ver {mn mx : Option VS} {imn imx : Bool} {x : VS} (h : collapseM mn mx imn imx = .ver x) :
    mn = some x ∨ mx = some x := by
  unfold collapseM at h
  repeat' split at h
  all_goals (cases h; try (first | exact .inl rfl | exact .inr rfl))

theorem normR_ver_ok (r : RM) (hk : r.ok) (x : VS) (h : normR r = .ver x) : VOK x := by
  unfold normR at h
  split at h
  · cases h
  · rename_i mx imx hh
    obtain ⟨bn, -⟩ := normLo_ok r.lo r.il hk.1
    obtain ⟨bx, -⟩ := normHi_some r.hi r.ih hk.2 mx imx hh
    rcases collapse_ver h with e | e
    · rw [e] at bn; exact bn
    · rw [e] at bx; exact bx

end HexSolverLaws
