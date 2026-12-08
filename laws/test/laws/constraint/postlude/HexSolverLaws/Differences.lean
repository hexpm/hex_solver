module

public import Lynx
public import HexSolverLaws.Intersect

@[expose] public section

open Lynx

/-!
`HexSolver.Constraint.difference/2` on constraints of any type.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest

/-- A version or a range. -/
def isPiece : CM → Bool
  | .ver _ => true
  | .range _ => true
  | _ => false

/-- `difference/2` on two pieces. -/
def diffP : CM → CM → DM
  | .range l, .range r => (diffR l r).getD (.one .empty)
  | .range l, .ver x =>
    if allowsR l x then
      if singleR l then .one .empty
      else if oeqB l.lo (some x) then .one (.range { l with il := false })
      else if oeqB l.hi (some x) then .one (.range { l with ih := false })
      else .two (.range { l with hi := some x, ih := false }) (.range { l with lo := some x, il := false })
    else .one (.range l)
  | .ver w, u => if allowsC u w then .one .empty else .one (.ver w)
  | c, _ => .one c

open Elixir.HexSolver in
theorem diff_ver_code (D D' : Dispatcher) (hD : D.inner = some D') (w : VS) (t : Term) (b : Bool)
    (h : Constraint.«allows?/2» D' t w.term = .ok (boolT b)) :
    Constraint.«difference/2» D w.term t = .ok (if b then CM.empty.term else w.term) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps
  cases b <;> simp [h]

open Elixir.HexSolver in
theorem diff_piece_code (D D' : Dispatcher) (hD : D.inner = some D') (x u : CM) (hx : isPiece x = true)
    (hu : isPiece u = true) : Constraint.«difference/2» D x.term u.term = .ok (diffP x u).term := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu
  · rename_i w y
    rw [diff_ver_code D D' hD w _ _ (constraint_allows_code D' (.ver y) w)]
    simp only [diffP]
    split <;> rfl
  · rename_i w r
    rw [diff_ver_code D D' hD w _ _ (constraint_allows_code D' (.range r) w)]
    simp only [diffP]
    split <;> rfl
  · rename_i l y
    rw [diff_version_code D D' hD l y]
    simp only [diffP]
    split <;> (try split) <;> (try split) <;> (try split) <;> rfl
  · rename_i l r
    obtain ⟨d, hd⟩ := diff_some l r
    rw [diff_code D D' hD l r d hd]
    simp [diffP, hd]

theorem diffP_model (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) (ax : AccOK x) (v : VS) :
    allowsD (diffP x u) v = (allowsC x v && !allowsC u v) := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu
  · rename_i w y
    simp only [diffP]
    by_cases e : vc w v = .eq
    · rw [allowsC_congr (.ver y) w v e]
      cases allowsC (.ver y) v <;> simp [allowsD, allowsC, e]
    · have f : (vc w v == .eq) = false := by simpa using e
      cases allowsC (.ver y) w <;> simp [allowsD, allowsC, f]
  · rename_i w r
    simp only [diffP]
    by_cases e : vc w v = .eq
    · rw [allowsC_congr (.range r) w v e]
      cases allowsC (.range r) v <;> simp [allowsD, allowsC, e]
    · have f : (vc w v == .eq) = false := by simpa using e
      cases allowsC (.range r) w <;> simp [allowsD, allowsC, f]
  · rename_i l y
    have comm : (vc y v == .eq) = (vc v y == .eq) := vc_beq_comm y v
    simp only [diffP, allowsC, comm]
    by_cases a : allowsR l y = true
    · simp only [a, ite_true]
      by_cases s : singleR l = true
      · simp only [s, ite_true, allowsD, allowsC]
        exact (minus_single l y v ax.1 s a).symm
      simp only [s, Bool.false_eq_true, ite_false]
      by_cases m : oeqB l.lo (some y) = true
      · obtain ⟨lo, hi, il, ih⟩ := l
        cases lo with
        | none => simp [oeqB] at m
        | some w =>
          simp only [m, ite_true, allowsD, allowsC]
          exact minus_min _ w y v rfl (by simpa [oeqB] using m) a
      · by_cases n : oeqB l.hi (some y) = true
        · obtain ⟨lo, hi, il, ih⟩ := l
          cases hi with
          | none => simp [oeqB] at n
          | some w =>
            simp only [m, n, Bool.false_eq_true, ite_true, ite_false, allowsD, allowsC]
            exact minus_max _ w y v rfl (by simpa [oeqB] using n) a
        · simp only [m, n, Bool.false_eq_true, ite_false, allowsD, allowsC]
          exact minus_split l y v a
    · simp only [a, Bool.false_eq_true, ite_false, allowsD, allowsC]
      exact minus_out l y v (by simpa using a)
  · rename_i l r
    obtain ⟨d, hd⟩ := diff_some l r
    simp only [diffP, hd, Option.getD_some, allowsC]
    exact diff_model l r v d hd

/-! ### The parts of a range minus a range -/

/-- A part of `l`: a normalizable valid piece whose maximum is at most that of `l`. -/
structure PartOK (l : RM) (c : CM) : Prop where
  piece : isPiece c = true
  acc : AccOK c
  valid : validR (toR c) = true
  hi : ∀ v, highOK (toR c).hi (toR c).ih v = true → highOK l.hi l.ih v = true

theorem before_hi (l : RM) (y v : VS) (i : Bool) (s : slower l ⟨some y, none, i, false⟩ = false)
    (h : highOK (some y) (!i) v = true) : highOK l.hi l.ih v = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys hi ++ [y.key, v.key])
  revert s h
  cases hi <;> cases ih <;> cases i <;> (try simp only [slower, highOK]) <;> hs_rank <;> intro s h <;> hs_omega

theorem slower_lo (l r : RM) : slower l r = slower l ⟨r.lo, none, r.il, false⟩ := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  rfl

theorem before_part (l r : RM) (gl : goodR l) (gr : goodR r) (s : slower l r = false) (b : CM)
    (h : beforeR l r = some (some b)) :
    PartOK l b ∧ ∀ v, allowsC b v = true → lowOK r.lo r.il v = false := by
  have below : ∀ v, allowsC b v = true → lowOK r.lo r.il v = false := by
    intro v hv
    have := before_allows l r v (some b) h
    simp only [optC, hv] at this
    cases e : lowOK r.lo r.il v
    · rfl
    · rw [e] at this; simp at this
  refine ⟨?_, below⟩
  obtain ⟨lv, lc, llo, lhi⟩ := gl
  obtain ⟨rv, rc, rlo, rhi⟩ := gr
  unfold beforeR at h
  split at h
  · rename_i al
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    simp only at h llo rlo
    split at h
    · cases lo with
      | none => simp at h
      | some x =>
        simp only at h
        split at h
        · cases h
          rename_i flags
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
          refine ⟨rfl, llo, by simp [toR, pointR, validR, vc_refl], ?_⟩
          intro v hv
          simp only [toR, pointR] at hv
          hs_keys (okeys hi ++ [x.key, v.key])
          revert lv hv
          cases hi <;> cases ih <;> (try simp only [validR, highOK]) <;> hs_rank <;> intro lv hv <;> hs_omega
        · simp at h
    · cases h
      cases lo' with
      | none => cases lo <;> simp [alower] at al
      | some y =>
        refine ⟨rfl, ⟨?_, llo, rlo⟩, ?_, ?_⟩
        · simp only [canonR] at lc ⊢; simp only [Bool.and_eq_true] at lc; simp [lc.1]
        · rename_i ne
          simp only [toR]
          hs_keys (okeys lo ++ [y.key])
          revert al ne
          cases lo <;> cases il <;> cases il' <;> (try simp only [alower, validR, oeqB]) <;> hs_rank <;>
            intro al ne <;> hs_omega
        · intro v hv
          rw [slower_lo] at s
          exact before_hi _ y v il' s hv
  · simp at h

theorem after_part (l r : RM) (gl : goodR l) (gr : goodR r) (a : CM) (h : afterR l r = some (some a)) :
    PartOK l a ∧ ahigher l r = true := by
  obtain ⟨lv, lc, llo, lhi⟩ := gl
  obtain ⟨rv, rc, rlo, rhi⟩ := gr
  unfold afterR at h
  split at h
  · rename_i ah
    refine ⟨?_, ah⟩
    obtain ⟨lo, hi, il, ih⟩ := l
    obtain ⟨lo', hi', il', ih'⟩ := r
    simp only at h lhi rhi
    split at h
    · cases hi with
      | none => simp at h
      | some x =>
        simp only at h
        split at h
        · cases h
          rename_i flags
          simp only [Bool.and_eq_true, Bool.not_eq_true'] at flags
          refine ⟨rfl, lhi, by simp [toR, pointR, validR, vc_refl], ?_⟩
          intro v hv
          simpa [toR, pointR, flags.1] using hv
        · simp at h
    · cases h
      cases hi' with
      | none => cases hi <;> simp [ahigher] at ah
      | some z =>
        refine ⟨rfl, ⟨?_, rhi, lhi⟩, ?_, fun v hv => hv⟩
        · simp only [canonR] at lc ⊢; simp only [Bool.and_eq_true] at lc; simp [lc.2]
        · rename_i ne
          simp only [toR]
          hs_keys (okeys hi ++ [z.key])
          revert ah ne
          cases hi <;> cases ih <;> cases ih' <;> (try simp only [ahigher, validR, oeqB]) <;> hs_rank <;>
            intro ah ne <;> hs_omega
  · simp at h

/-! ### `do_difference/3` -/

theorem append_list (l m : List Term) :
    Erlang.erlang.«++/2» (Term.list l) (Term.list m) = .ok (Term.list (l ++ m)) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    show Erlang.erlang.«++/2» (.cons x (Term.list xs)) (Term.list m) = _
    simp [Erlang.erlang.«++/2», ih]

/-- A step of `do_difference/3` on the heads of both lists. -/
inductive DStep where
  | dropR
  | pushL
  | split (f l : CM)
  | keep (c : RM)
  | push (c : RM)
  | drop

/-- The step of `do_difference/3` on the difference of two overlapping heads. -/
def stepOf (d : DM) (r : RM) : DStep :=
  match d with
  | .two f l => .split f l
  | .one .empty => .drop
  | .one c => if ahigher (toR c) r then .keep (toR c) else .push (toR c)

def dstep (x : CM) (r : RM) : DStep :=
  if slowerC (.range r) x then .dropR
  else if slowerC x (.range r) then .pushL
  else stepOf (diffP x (.range r)) r

theorem stepOf_one (c : CM) (r : RM) (hc : isPiece c = true) :
    stepOf (.one c) r = if ahigher (toR c) r then .keep (toR c) else .push (toR c) := by
  cases c <;> simp [isPiece] at hc <;> rfl

/-- `maybe_to_range/1` on a result of `difference/2`. -/
def mtr : DM → DM
  | .one (.ver w) => .one (.range (pointR w))
  | d => d

open Elixir.HexSolver in
theorem maybe_to_range_code (d : DM) : Constraint.«maybe_to_range/1» d.term = .ok (mtr d).term := by
  match d with
  | .one .empty => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr]
  | .one (.ver w) => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr, Constraint.«to_range/1», pointR]
  | .one (.range r) => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr]
  | .one .any => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr]
  | .two a b => simp [Constraint.«maybe_to_range/1», Term.getMapKeys, mtr]

/-- The shapes `difference/2` returns on pieces. -/
def shapeD : DM → Bool
  | .one .any => false
  | .one _ => true
  | .two a b => isPiece a && isPiece b

theorem diffR_shape (l r : RM) (d : DM) (h : diffR l r = some d) : shapeD d = true := by
  unfold diffR at h
  split at h
  · obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a, ha⟩ := after_some l r
    simp only [hb, ha, Option.some.injEq] at h
    subst h
    have sb : ∀ c, b = some c → isPiece c = true := by
      intro c hc; subst hc
      obtain ⟨y, -, (⟨x, rfl, -⟩ | ⟨rfl, -⟩)⟩ := before_shape l r c hb <;> rfl
    have sa : ∀ c, a = some c → isPiece c = true := by
      intro c hc; subst hc
      obtain ⟨y, -, (⟨x, rfl, -⟩ | ⟨rfl, -⟩)⟩ := after_shape l r c ha <;> rfl
    cases b <;> cases a <;> simp only [joinD, shapeD]
    · rename_i c; have := sa c rfl; cases c <;> simp_all [isPiece]
    · rename_i c; have := sb c rfl; cases c <;> simp_all [isPiece]
    · rename_i c c'; simp [sb c rfl, sa c' rfl]
  · simp only [Option.some.injEq] at h; subst h; rfl

theorem diffP_shape (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) : shapeD (diffP x u) = true := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu <;> simp only [diffP]
  · split <;> rfl
  · split <;> rfl
  · split
    · split
      · rfl
      · split
        · rfl
        · split <;> rfl
    · rfl
  · rename_i l r
    obtain ⟨d, hd⟩ := diff_some l r
    simp only [hd, Option.getD_some]
    exact diffR_shape l r d hd

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem do_difference_step (D D' D'' : Dispatcher) (hD : D.inner = some D') (hD' : D'.inner = some D'')
    (x : CM) (hx : isPiece x = true) (r : RM) (L : List CM) (R : List RM) (acc : List CM) :
    Constraint.«do_difference/3» D (Term.list ((x :: L).map CM.term)) (Term.list ((r :: R).map RM.term))
        (Term.list (acc.map CM.term)) =
      match dstep x r with
      | .dropR => Constraint.«do_difference/3» D' (Term.list ((x :: L).map CM.term)) (Term.list (R.map RM.term))
          (Term.list (acc.map CM.term))
      | .pushL => Constraint.«do_difference/3» D' (Term.list (L.map CM.term))
          (Term.list ((r :: R).map RM.term)) (Term.list ((x :: acc).map CM.term))
      | .split f l => Constraint.«do_difference/3» D' (Term.list ((l :: L).map CM.term))
          (Term.list (R.map RM.term)) (Term.list ((f :: acc).map CM.term))
      | .keep c => Constraint.«do_difference/3» D' (Term.list ((.range c :: L).map CM.term))
          (Term.list (R.map RM.term)) (Term.list (acc.map CM.term))
      | .push c => Constraint.«do_difference/3» D' (Term.list (L.map CM.term))
          (Term.list ((r :: R).map RM.term)) (Term.list ((.range c :: acc).map CM.term))
      | .drop => Constraint.«do_difference/3» D' (Term.list (L.map CM.term))
          (Term.list ((r :: R).map RM.term)) (Term.list (acc.map CM.term)) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«do_difference/3».eq_def]
  simp only [List.map_cons]
  have sl1 := slowerC_code (.range r) x (.inr ⟨r, rfl⟩) (by
    cases x <;> simp [isPiece] at hx
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩)
  have sl2 := slowerC_code x (.range r) (by
    cases x <;> simp [isPiece] at hx
    · exact .inl ⟨_, rfl⟩
    · exact .inr ⟨_, rfl⟩) (.inr ⟨r, rfl⟩)
  simp only [CM.term] at sl1 sl2
  have dc := diff_piece_code D' D'' hD' x (.range r) hx rfl
  simp only [CM.term] at dc
  simp only [sl1, Constraints.Range.«strictly_higher?/2», sl2, dstep, stepOf]
  cases h1 : slowerC (.range r) x
  · cases h2 : slowerC x (.range r)
    · simp only [dc]
      simp only [Erlang.erlang.«/=/2», boolT, bind, Except.bind]
      simp
      have shape := diffP_shape x (.range r) hx rfl
      generalize diffP x (.range r) = d at shape
      rw [maybe_to_range_code d]
      rcases d with c | ⟨a, b⟩
      · cases c with
        | empty => simp [mtr, Term.getMapKeys]
        | any => simp [shapeD] at shape
        | ver w =>
          simp [mtr, Term.getMapKeys, ahigher_code, toR]
          by_cases h : ahigher (pointR w) r = true
          · simp [h]
          · simp at h; simp [h]
        | range c =>
          simp [mtr, Term.getMapKeys, ahigher_code, toR]
          by_cases h : ahigher c r = true
          · simp [h]
          · simp at h; simp [h]
      · simp [mtr, Term.getMapKeys]
    · simp [Erlang.erlang.«/=/2»]
  · simp [Erlang.erlang.«/=/2»]

open Elixir.HexSolver in
theorem do_difference_right_nil (D D' : Dispatcher) (hD : D.inner = some D') (n : Nat) (hn : D' = DT n)
    (L acc : List CM) (ok : ∀ c ∈ acc.reverse ++ L, AccOK c) :
    Constraint.«do_difference/3» D (Term.list (L.map CM.term)) .nil (Term.list (acc.map CM.term)) =
      .ok (fromL (acc.reverse ++ L)).term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD hn
  have fl := from_list_code n (acc.reverse ++ L) ok
  rw [List.map_append, List.map_reverse] at fl
  rw [Constraint.«do_difference/3».eq_def]
  simp [reverse_list, append_list, fl]

open Elixir.HexSolver in
theorem do_difference_left_nil (D D' : Dispatcher) (hD : D.inner = some D') (n : Nat) (hn : D' = DT n)
    (r : RM) (R : List RM) (acc : List CM) (ok : ∀ c ∈ acc, AccOK c) :
    Constraint.«do_difference/3» D .nil (Term.list ((r :: R).map RM.term)) (Term.list (acc.map CM.term)) =
      .ok (fromL acc.reverse).term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD hn
  have fl := from_list_code n acc.reverse (fun c hc => ok c (List.mem_reverse.mp hc))
  rw [List.map_reverse] at fl
  rw [Constraint.«do_difference/3».eq_def]
  simp [reverse_list, fl]

/-- A piece `do_difference/3` handles: normalizable, with a valid range. -/
def PieceG (y : CM) : Prop := isPiece y = true ∧ AccOK y ∧ validR (toR y) = true

theorem pieceG_good {y : CM} (h : PieceG y) : goodR (toR y) := by
  obtain ⟨p, a, v⟩ := h
  cases y <;> simp [isPiece] at p
  · exact good_point _ a
  · exact ⟨v, a⟩

theorem allows_toR' (c : CM) (h : isPiece c = true) (v : VS) : allowsR (toR c) v = allowsC c v := by
  cases c <;> simp [isPiece] at h
  · exact allows_point _ v
  · rfl

theorem slowerC_toR' (p q : CM) (hp : isPiece p = true) (hq : isPiece q = true) (h : slowerC p q = true) :
    slower (toR p) (toR q) = true := by
  cases p <;> simp [isPiece] at hp <;> cases q <;> simp [isPiece] at hq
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

/-- The maximum of `c` is at most that of `x`. -/
def HiLE (c x : RM) : Prop := ∀ v, highOK c.hi c.ih v = true → highOK x.hi x.ih v = true

/-- What a step of `do_difference/3` knows about its result. -/
def StepFacts (x : CM) (r : RM) : DStep → Prop
  | .dropR => slower r (toR x) = true
  | .pushL => slower (toR x) r = true
  | .split f l => PieceG f ∧ PieceG l ∧ (∀ v, allowsC f v = true → lowOK r.lo r.il v = false) ∧
      ahigher (toR x) r = true ∧ HiLE (toR l) (toR x) ∧
      ∀ v, (allowsC f v || allowsC l v) = (allowsC x v && !allowsR r v)
  | .keep c => PieceG (.range c) ∧ HiLE c (toR x) ∧ ahigher c r = true ∧
      ∀ v, allowsR c v = (allowsC x v && !allowsR r v)
  | .push c => PieceG (.range c) ∧ ahigher c r = false ∧ ∀ v, allowsR c v = (allowsC x v && !allowsR r v)
  | .drop => ∀ v, (allowsC x v && !allowsR r v) = false

theorem part_pieceG {l : RM} {c : CM} (h : PartOK l c) : PieceG c := ⟨h.piece, h.acc, h.valid⟩

theorem part_range {l : RM} {c : CM} (h : PartOK l c) : PieceG (.range (toR c)) := by
  refine ⟨rfl, ?_, h.valid⟩
  have g := pieceG_good (part_pieceG h)
  exact ⟨g.2.1, g.2.2.1, g.2.2.2⟩

/-- The facts of a step whose difference is one piece. -/
theorem one_facts (x c : CM) (r : RM) (pc : PieceG (.range (toR c))) (hi : HiLE (toR c) (toR x))
    (hc : isPiece c = true) (model : ∀ v, allowsC c v = (allowsC x v && !allowsR r v)) :
    StepFacts x r (if ahigher (toR c) r then .keep (toR c) else .push (toR c)) := by
  have m : ∀ v, allowsR (toR c) v = (allowsC x v && !allowsR r v) := fun v => by
    rw [allows_toR' c hc, model]
  split
  · rename_i ah; exact ⟨pc, hi, ah, m⟩
  · rename_i ah; exact ⟨pc, by simpa using ah, m⟩

theorem step_facts (x : CM) (r : RM) (hx : PieceG x) (gr : goodR r) : StepFacts x r (dstep x r) := by
  unfold dstep
  by_cases h1 : slowerC (.range r) x = true
  · simp only [h1, ite_true, StepFacts]
    exact slowerC_toR' (.range r) x rfl hx.1 h1
  simp only [h1, Bool.false_eq_true, ite_false]
  by_cases h2 : slowerC x (.range r) = true
  · simp only [h2, ite_true, StepFacts]
    exact slowerC_toR' x (.range r) hx.1 rfl h2
  simp only [h2, Bool.false_eq_true, ite_false]
  have model := diffP_model x (.range r) hx.1 rfl hx.2.1
  have gx := pieceG_good hx
  obtain ⟨px, ax, vx⟩ := hx
  cases x with
  | ver w =>
    simp only [diffP] at model ⊢
    by_cases a : allowsR r w = true
    · simp only [allowsC, a, ite_true, stepOf, StepFacts]
      intro v
      have := model v
      simp only [allowsC, a, ite_true, allowsD] at this
      exact this.symm
    · simp only [allowsC, a, Bool.false_eq_true, ite_false, stepOf_one (.ver w) r rfl]
      refine one_facts (.ver w) (.ver w) r ⟨rfl, ⟨rfl, ax, ax⟩, vx⟩ (fun v h => h) rfl (fun v => ?_)
      have := model v
      simp only [allowsC, a, Bool.false_eq_true, ite_false, allowsD] at this
      exact this
  | range l =>
    have an : anyR l r = true := by
      simp only [slowerC, Bool.not_eq_true] at h1 h2
      simp [anyR, h1, h2]
    have s : slower l r = false := by simpa [slowerC] using h2
    obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a, ha⟩ := after_some l r
    have hd : diffR l r = some (joinD b a) := by simp [diffR, an, hb, ha]
    simp only [diffP, hd, Option.getD_some] at model ⊢
    cases b with
    | none =>
      cases a with
      | none =>
        simp only [joinD, stepOf, StepFacts]
        intro v
        have := model v
        simp only [joinD, allowsD, allowsC] at this
        exact this.symm
      | some a =>
        obtain ⟨pa, -⟩ := after_part l r gx gr a ha
        simp only [joinD, stepOf_one a r pa.piece]
        exact one_facts (.range l) a r (part_range pa) pa.hi pa.piece (fun v => by
          have := model v; simp only [joinD, allowsD] at this; exact this)
    | some b =>
      obtain ⟨pb, below⟩ := before_part l r gx gr s b hb
      cases a with
      | none =>
        simp only [joinD, stepOf_one b r pb.piece]
        exact one_facts (.range l) b r (part_range pb) pb.hi pb.piece (fun v => by
          have := model v; simp only [joinD, allowsD] at this; exact this)
      | some a =>
        obtain ⟨pa, ah⟩ := after_part l r gx gr a ha
        simp only [joinD, stepOf, StepFacts]
        exact ⟨part_pieceG pb, part_pieceG pa, below, ah, pa.hi, fun v => by
          have := model v; simp only [joinD, allowsD] at this; exact this⟩
  | empty => simp [isPiece] at px
  | any => simp [isPiece] at px

/-- The left list of `do_difference/3`: a head, below every piece of the
ordered rest. -/
def LOK : List CM → Prop
  | [] => True
  | x :: T => PieceG x ∧ (∀ v, highOK (toR x).hi (toR x).ih v = true → anyC T v = false) ∧
      SortedR (T.map toR) ∧ ∀ y ∈ T, PieceG y

theorem allowsL_toR (T : List CM) (h : ∀ y ∈ T, PieceG y) (v : VS) : allowsL (T.map toR) v = anyC T v := by
  simp only [allowsL, anyC, List.any_map]
  exact any_congr_mem T _ _ (fun y hy => allows_toR' y (h y hy).1 v)

theorem lok_tail (x : CM) (T : List CM) (h : LOK (x :: T)) : LOK T := by
  obtain ⟨-, -, sorted, pieces⟩ := h
  match T, sorted, pieces with
  | [], _, _ => trivial
  | y :: T', sorted, pieces =>
    refine ⟨pieces y List.mem_cons_self, fun v hv => ?_, sorted_tail sorted,
      fun z hz => pieces z (List.mem_cons_of_mem _ hz)⟩
    have := chain_below (toR y) (T'.map toR) sorted (fun s hs => by
      obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hs
      exact (pieces z (List.mem_cons_of_mem _ hz)).2.2) v hv
    rwa [allowsL_toR T' (fun z hz => pieces z (List.mem_cons_of_mem _ hz))] at this

theorem allowsC_range (r : RM) (v : VS) : allowsC (.range r) v = allowsR r v := rfl

theorem anyC_cons (c : CM) (cs : List CM) (v : VS) : anyC (c :: cs) v = (allowsC c v || anyC cs v) := by
  simp [anyC]

theorem anyC_append (a b : List CM) (v : VS) : anyC (a ++ b) v = (anyC a v || anyC b v) := by
  simp [anyC, List.any_append]

theorem do_difference_spec : ∀ (k : Nat) (L : List CM) (R : List RM) (acc : List CM), L.length + R.length ≤ k →
    LOK L → (∀ r ∈ R, goodR r) → SortedR R → (∀ c ∈ acc, AccOK c) →
    ∀ n, ∃ g : GM, Elixir.HexSolver.Constraint.«do_difference/3» (DT (n + k + 2)) (Term.list (L.map CM.term))
        (Term.list (R.map RM.term)) (Term.list (acc.map CM.term)) = .ok g.term ∧
      ∀ v, allowsG g v = (anyC acc v || (anyC L v && !allowsL R v))
  | k, L, [], acc, _, hL, _, _, ok, n => by
    refine ⟨fromL (acc.reverse ++ L), do_difference_right_nil _ _ (ofTable_inner _ _) _ rfl L acc ?_,
      fun v => by simp [allows_fromL, anyC_append, anyC_reverse, allowsL]⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact ok c (List.mem_reverse.mp hc)
    · match L, hL, hc with
      | [], _, hc => simp at hc
      | x :: T, ⟨px, _, _, pT⟩, hc =>
        rcases List.mem_cons.mp hc with rfl | hc
        · exact px.2.1
        · exact (pT c hc).2.1
  | k, [], r :: R, acc, _, _, _, _, ok, n =>
    ⟨fromL acc.reverse, do_difference_left_nil _ _ (ofTable_inner _ _) _ rfl r R acc ok,
      fun v => by simp [allows_fromL, anyC]⟩
  | 0, x :: T, r :: R, _, hk, _, _, _, _, _ => by simp at hk
  | k + 1, x :: T, r :: R, acc, hk, hL, gR, sR, ok, n => by
    simp only [List.length_cons] at hk
    have hx := hL.1
    have gx := pieceG_good hx
    have gr := gR r List.mem_cons_self
    have gR' : ∀ s ∈ R, goodR s := fun s hs => gR s (List.mem_cons_of_mem _ hs)
    have vR' : ∀ s ∈ R, validR s = true := fun s hs => (gR' s hs).1
    have hT := lok_tail x T hL
    have below := hL.2.1
    -- A version in `r` is in no later range.
    have rest : ∀ v, highOK r.hi r.ih v = true → allowsL R v = false := chain_below r R sR vR'
    rw [do_difference_step (DT (n + (k + 1) + 2)) (DT (n + k + 2)) (DT (n + k + 1))
      (ofTable_inner _ _) (ofTable_inner _ _) x hx.1 r T R acc]
    have facts := step_facts x r hx gr
    generalize dstep x r = st at facts ⊢
    cases st with
    | dropR =>
      obtain ⟨g, hg, ag⟩ := do_difference_spec k (x :: T) R acc (by simp; omega) hL gR' (sorted_tail sR) ok n
      refine ⟨g, hg, fun v => ?_⟩
      have gap : (allowsR r v && (allowsC x v || anyC T v)) = false := by
        cases hr : allowsR r v
        · rfl
        · have hi : highOK r.hi r.ih v = true := by simp [allowsR] at hr; exact hr.2
          have lo := disjoint r (toR x) v facts
          simp only [hi, Bool.true_and] at lo
          have xh := below_high (toR x) v gx.1 lo
          rw [← allows_toR' x hx.1 v, allowsR, lo, below v xh]
          rfl
      rw [ag, anyC_cons, allowsL_cons]
      revert gap
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;> simp
    | pushL =>
      obtain ⟨g, hg, ag⟩ := do_difference_spec k T (r :: R) (x :: acc) (by simp; omega) hT gR sR
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc <;> first | exact hx.2.1 | exact ok c hc) n
      refine ⟨g, hg, fun v => ?_⟩
      have gap : (allowsC x v && (allowsR r v || allowsL R v)) = false := by
        cases hxv : allowsC x v
        · rfl
        · rw [← allows_toR' x hx.1 v] at hxv
          have hi : highOK (toR x).hi (toR x).ih v = true := by simp [allowsR] at hxv; exact hxv.2
          have lo := disjoint (toR x) r v facts
          simp only [hi, Bool.true_and] at lo
          have rh := below_high r v gr.1 lo
          simp [allowsR, lo, rest v rh]
      rw [ag, anyC_cons, anyC_cons, allowsL_cons]
      revert gap
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;> simp
    | split f l =>
      obtain ⟨pf, pl, fbelow, ah, hil, model⟩ := facts
      have hL' : LOK (l :: T) := ⟨pl, fun v hv => below v (hil v hv), hL.2.2.1, hL.2.2.2⟩
      obtain ⟨g, hg, ag⟩ := do_difference_spec k (l :: T) R (f :: acc) (by simp; omega) hL' gR' (sorted_tail sR)
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc <;> first | exact pf.2.1 | exact ok c hc) n
      refine ⟨g, hg, fun v => ?_⟩
      have g1 : (allowsC f v && allowsL R v) = false := by
        cases hf : allowsC f v
        · rfl
        · simp [rest v (below_high r v gr.1 (fbelow v hf))]
      have g2 : (allowsR r v && anyC T v) = false := by
        cases hr : allowsR r v
        · rfl
        · have hi : highOK r.hi r.ih v = true := by simp [allowsR] at hr; exact hr.2
          simp [below v (ahigher_true (toR x) r v ah hi)]
      have m := model v
      rw [ag, anyC_cons, anyC_cons, anyC_cons, allowsL_cons]
      revert g1 g2 m
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;>
        cases allowsC f v <;> cases allowsC l v <;> simp
    | keep c =>
      obtain ⟨pc, hic, ah, model⟩ := facts
      have hL' : LOK (.range c :: T) := ⟨pc, fun v hv => below v (hic v hv), hL.2.2.1, hL.2.2.2⟩
      obtain ⟨g, hg, ag⟩ := do_difference_spec k (.range c :: T) R acc (by simp; omega) hL' gR' (sorted_tail sR) ok n
      refine ⟨g, hg, fun v => ?_⟩
      have g2 : (allowsR r v && anyC T v) = false := by
        cases hr : allowsR r v
        · rfl
        · have hi : highOK r.hi r.ih v = true := by simp [allowsR] at hr; exact hr.2
          simp [below v (hic v (ahigher_true c r v ah hi))]
      have m := model v
      rw [ag, anyC_cons, anyC_cons, allowsL_cons, allowsC_range]
      revert g2 m
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;>
        cases allowsR c v <;> simp
    | push c =>
      obtain ⟨pc, ah, model⟩ := facts
      obtain ⟨g, hg, ag⟩ := do_difference_spec k T (r :: R) (.range c :: acc) (by simp; omega) hT gR sR
        (fun y hy => by rcases List.mem_cons.mp hy with rfl | hy <;> first | exact pc.2.1 | exact ok y hy) n
      refine ⟨g, hg, fun v => ?_⟩
      have g1 : (allowsR c v && allowsL R v) = false := by
        cases hc : allowsR c v
        · rfl
        · have hi : highOK c.hi c.ih v = true := by simp [allowsR] at hc; exact hc.2
          simp [rest v (ahigher_false c r v ah hi)]
      have m := model v
      rw [ag, anyC_cons, anyC_cons, allowsL_cons, allowsC_range]
      revert g1 m
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;>
        cases allowsR c v <;> simp
    | drop =>
      obtain ⟨g, hg, ag⟩ := do_difference_spec k T (r :: R) acc (by simp; omega) hT gR sR ok n
      refine ⟨g, hg, fun v => ?_⟩
      have m := facts v
      rw [ag, anyC_cons, allowsL_cons]
      revert m
      cases allowsR r v <;> cases allowsC x v <;> cases anyC T v <;> cases allowsL R v <;> cases anyC acc v <;> simp

/-! ### A range minus a union -/

/-- The reduction of `difference/2` on a range and a union: the current part,
which is empty once a part is covered, and the parts below it. -/
def rwRun : List CM → CM → List CM → CM × List CM
  | [], x, acc => (x, acc)
  | u :: us, x, acc =>
    if slowerC u x then rwRun us x acc
    else if slowerC x u then (x, acc)
    else match diffP x u with
      | .two f l => rwRun us l (f :: acc)
      | .one .empty => (.empty, acc)
      | .one c => rwRun us c acc

/-- The accumulator of the reduction as a term. -/
@[reducible] def rwTerm (st : CM × List CM) : Term :=
  .tuple #[st.1.term, Term.list (st.2.map CM.term)]

/-- The constraint `difference/2` builds from the reduction. -/
def rwFinal : CM × List CM → GM
  | (.empty, acc) => fromL acc.reverse
  | (x, []) => .one x
  | (x, acc) => .union (x :: acc).reverse

/-- One step of the reduction. -/
def rwStep (u x : CM) (acc : List CM) : Term :=
  if slowerC u x then .tuple #[.atom "cont", rwTerm (x, acc)]
  else if slowerC x u then .tuple #[.atom "halt", rwTerm (x, acc)]
  else match diffP x u with
    | .two f l => .tuple #[.atom "cont", rwTerm (l, f :: acc)]
    | .one .empty => .tuple #[.atom "halt", rwTerm (.empty, acc)]
    | .one c => .tuple #[.atom "cont", rwTerm (c, acc)]

theorem piece_cases {c : CM} (h : isPiece c = true) : (∃ x, c = .ver x) ∨ (∃ r, c = .range r) := by
  cases c <;> simp [isPiece] at h
  · exact .inl ⟨_, rfl⟩
  · exact .inr ⟨_, rfl⟩

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem diff_fun_code (n : Nat) (u x : CM) (hu : isPiece u = true) (hx : isPiece x = true) (acc : List CM) :
    Constraint.«-difference/2-fun-0-/2» (DT (n + 1)) u.term (.tuple #[x.term, Term.list (acc.map CM.term)]) =
      .ok (rwStep u x acc) := by
  have sl1 := slowerC_code u x (piece_cases hu) (piece_cases hx)
  have sl2 := slowerC_code x u (piece_cases hx) (piece_cases hu)
  have dc := diff_piece_code (DT (n + 1)) (DT n) (ofTable_inner _ _) x u hx hu
  have shape := diffP_shape x u hx hu
  rw [Constraint.«-difference/2-fun-0-/2».eq_def]
  simp only [sl1, Constraints.Range.«strictly_higher?/2», sl2, rwStep]
  cases h1 : slowerC u x
  · cases h2 : slowerC x u
    · simp only [Erlang.erlang.«/=/2», boolT, bind, Except.bind, dc]
      simp
      generalize diffP x u = d at shape
      rcases d with c | ⟨a, b⟩
      · cases c with
        | empty => simp [Term.getMapKeys]
        | any => simp [shapeD] at shape
        | ver w => simp [Term.getMapKeys]
        | range c => simp [Term.getMapKeys]
      · simp [Term.getMapKeys]
    · simp [Erlang.erlang.«/=/2»]
  · simp [Erlang.erlang.«/=/2»]

theorem diff_fun (n : Nat) (u st : Term) :
    (DT (n + 1)).pure (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 2 #[]) #[u, st] =
      Elixir.HexSolver.Constraint.«-difference/2-fun-0-/2» (DT n) u st := by
  rfl

theorem rw_piece (x u : CM) (hx : isPiece x = true) (hu : isPiece u = true) :
    (∀ f l, diffP x u = .two f l → isPiece l = true) ∧
      (∀ c, diffP x u = .one c → c ≠ .empty → isPiece c = true) := by
  have shape := diffP_shape x u hx hu
  constructor
  · intro f l h; rw [h] at shape; simp [shapeD] at shape; exact shape.2
  · intro c h ne; rw [h] at shape; cases c <;> simp_all [shapeD, isPiece]

theorem list_reduce_code (n : Nat) : ∀ (ps : List CM) (x : CM) (acc : List CM), (∀ p ∈ ps, isPiece p = true) →
    isPiece x = true → ∃ tag, Elixir.Enumerable.List.«reduce/3» (DT (n + 2)) (Term.list (ps.map CM.term))
      (.tuple #[.atom "cont", rwTerm (x, acc)])
      (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 2 #[]) =
        .ok (.tuple #[tag, rwTerm (rwRun ps x acc)])
  | [], x, acc, _, _ => ⟨.atom "done", by simp [Elixir.Enumerable.List.«reduce/3», rwRun]⟩
  | u :: us, x, acc, hps, hx => by
    have hu := hps u List.mem_cons_self
    have hus : ∀ p ∈ us, isPiece p = true := fun p hp => hps p (List.mem_cons_of_mem _ hp)
    obtain ⟨tl, tc⟩ := rw_piece x u hx hu
    rw [Elixir.Enumerable.List.«reduce/3».eq_def]
    simp only [List.map_cons]
    rw [diff_fun, diff_fun_code n u x hu hx acc]
    simp only [bind, Except.bind, rwStep, rwRun]
    by_cases h1 : slowerC u x = true
    · simp only [h1, ite_true]
      exact list_reduce_code n us x acc hus hx
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : slowerC x u = true
      · simp only [h2, ite_true]
        exact ⟨.atom "halted", by simp [Elixir.Enumerable.List.«reduce/3»]⟩
      · simp only [h2, Bool.false_eq_true, ite_false]
        generalize hd : diffP x u = d at tl tc
        rcases d with c | ⟨f, l⟩
        · by_cases e : c = .empty
          · subst e
            exact ⟨.atom "halted", by simp [Elixir.Enumerable.List.«reduce/3»]⟩
          · have := list_reduce_code n us c acc hus (tc c rfl e)
            cases c <;> simp_all
        · exact list_reduce_code n us l (f :: acc) hus (tl f l rfl)

theorem impl_for_list (l : List Term) :
    Elixir.Enumerable.«impl_for!/1» (Term.list l) = .ok (.atom "Elixir.Enumerable.List") := by
  cases l <;> simp [Elixir.Enumerable.«impl_for!/1», Elixir.Enumerable.«impl_for/1»]

theorem reduce_while_code (n : Nat) (ps : List CM) (x : CM) (hps : ∀ p ∈ ps, isPiece p = true)
    (hx : isPiece x = true) :
    Elixir.Enum.«reduce_while/3» (DT (n + 2)) (Term.list (ps.map CM.term)) (rwTerm (x, []))
      (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 2 #[]) =
        .ok (rwTerm (rwRun ps x [])) := by
  obtain ⟨tag, h⟩ := list_reduce_code n ps x [] hps hx
  simp [Elixir.Enum.«reduce_while/3», Elixir.Enumerable.«reduce/3», impl_for_list, h,
    Erlang.erlang.«element/2»]

set_option maxHeartbeats 1000000 in
open Elixir.HexSolver in
theorem diff_range_union_code (D D' : Dispatcher) (hD : D.inner = some D') (n : Nat) (hn : D' = DT n) (l : RM)
    (ps : List CM) (x : CM) (acc : List CM) (ok : ∀ c ∈ acc, AccOK c)
    (h : Elixir.Enum.«reduce_while/3» D' (Term.list (ps.map CM.term)) (.tuple #[l.term, .nil])
      (.function false "Elixir.HexSolver.Constraint" "-difference/2-fun-0-" 2 #[]) = .ok (rwTerm (x, acc))) :
    Constraint.«difference/2» D l.term (unionL ps) = .ok (rwFinal (x, acc)).term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps
  simp [h]
  cases x with
  | empty =>
    have fl := from_list_code n acc.reverse (fun c hc => ok c (List.mem_reverse.mp hc))
    rw [List.map_reverse, ← hn] at fl
    simp [reverse_list, fl, rwFinal]
  | ver w =>
    match acc with
    | [] => simp [rwFinal]
    | a :: rest =>
      have := reverse_list D' ((CM.ver w :: a :: rest).map CM.term)
      simp only [List.map_cons] at this
      simp [this, rwFinal]
  | range r =>
    match acc with
    | [] => simp [rwFinal]
    | a :: rest =>
      have := reverse_list D' ((CM.range r :: a :: rest).map CM.term)
      simp only [List.map_cons] at this
      simp [this, rwFinal]
  | any =>
    match acc with
    | [] => simp [rwFinal]
    | a :: rest =>
      have := reverse_list D' ((CM.any :: a :: rest).map CM.term)
      simp only [List.map_cons] at this
      simp [this, rwFinal]

theorem slowerC_disjoint (p q : CM) (hp : isPiece p = true) (hq : isPiece q = true) (h : slowerC p q = true)
    (v : VS) : (allowsC p v && allowsC q v) = false := by
  have d := disjoint (toR p) (toR q) v (slowerC_toR' p q hp hq h)
  rw [← allows_toR' p hp, ← allows_toR' q hq]
  simp only [allowsR]
  revert d
  cases lowOK (toR p).lo (toR p).il v <;> cases highOK (toR p).hi (toR p).ih v <;>
    cases lowOK (toR q).lo (toR q).il v <;> cases highOK (toR q).hi (toR q).ih v <;> simp

/-- A version lower than the minimum of `w`, a valid range, is in no range of
an ordered list starting with `w`. -/
theorem below_list (w : RM) (rest : List RM) (h : SortedR (w :: rest)) (valid : ∀ s ∈ w :: rest, validR s = true)
    (v : VS) (lo : lowOK w.lo w.il v = false) : allowsL (w :: rest) v = false := by
  rw [allowsL_cons]
  have hi := below_high w v (valid w List.mem_cons_self) lo
  simp [allowsR, lo, chain_below w rest h (fun s hs => valid s (List.mem_cons_of_mem _ hs)) v hi]

theorem diffR_two (l r : RM) (f a : CM) (h : diffR l r = some (.two f a)) :
    beforeR l r = some (some f) ∧ afterR l r = some (some a) := by
  unfold diffR at h
  split at h
  · obtain ⟨b, hb⟩ := before_some l r
    obtain ⟨a', ha⟩ := after_some l r
    simp only [hb, ha, Option.some.injEq] at h
    cases b <;> cases a' <;> simp [joinD] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hb, ha⟩
  · simp at h

theorem two_first_below (x u f l : CM) (hx : isPiece x = true) (hu : isPiece u = true)
    (h : diffP x u = .two f l) (v : VS) (hf : allowsC f v = true) : lowOK (toR u).lo (toR u).il v = false := by
  cases x <;> simp [isPiece] at hx <;> cases u <;> simp [isPiece] at hu
  · simp only [diffP] at h; split at h <;> simp at h
  · simp only [diffP] at h; split at h <;> simp at h
  · rename_i lr y
    simp only [diffP] at h
    split at h
    · split at h
      · simp at h
      · split at h
        · simp at h
        · split at h
          · simp at h
          · simp only [DM.two.injEq] at h
            obtain ⟨rfl, -⟩ := h
            simp only [allowsC, allowsR, Bool.and_eq_true] at hf
            have hv := hf.2
            simp only [toR, pointR]
            hs_keys [y.key, v.key]
            revert hv
            simp only [highOK, lowOK]
            hs_rank
            intro hv
            hs_omega
    · simp at h
  · rename_i lr r
    obtain ⟨d, hd⟩ := diff_some lr r
    simp only [diffP, hd, Option.getD_some] at h
    subst h
    obtain ⟨hb, -⟩ := diffR_two lr r f l hd
    have := before_allows lr r v (some f) hb
    simp only [optC, hf] at this
    simp only [toR]
    cases e : lowOK r.lo r.il v
    · rfl
    · rw [e] at this; simp at this

theorem pieceOK_isPiece {c : CM} (h : PieceOK c) : isPiece c = true := by
  cases c <;> first | rfl | exact h.elim

theorem anyC_toR (us : List CM) (oks : ∀ u ∈ us, PieceOK u) (v : VS) : allowsL (us.map toR) v = anyC us v := by
  simp only [allowsL, anyC, List.any_map]
  exact any_congr_mem us _ _ (fun c hc => allows_toR c (oks c hc) v)

/-- A version at or below the maximum of `u`, the first piece of an ordered
union, and not in `u` is in no piece of the union. -/
theorem union_below (u : CM) (us : List CM) (oks : ∀ p ∈ u :: us, PieceOK p) (chain : ChainA (u :: us)) (v : VS)
    (lo : lowOK (toR u).lo (toR u).il v = false) : anyC (u :: us) v = false := by
  have sorted := sorted_toR (u :: us) oks chain
  have := below_list (toR u) (us.map toR) sorted (fun s hs => by
    have hs' : s ∈ (u :: us).map toR := by simpa using hs
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hs'
    exact (good_toR c (oks c hc)).1) v lo
  rw [← List.map_cons, anyC_toR (u :: us) oks] at this
  exact this

theorem chain_tail {u : CM} {us : List CM} (h : ChainA (u :: us)) : ChainA us := by
  cases us with
  | nil => trivial
  | cons => exact h.2

theorem valid_minOff (l : RM) (y : VS) (lv : validR l = true) (s : singleR l = false)
    (m : oeqB l.lo (some y) = true) : validR { l with il := false } = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  cases lo with
  | none => simp [oeqB] at m
  | some w =>
    hs_keys (okeys hi ++ [w.key, y.key])
    revert lv s m
    cases hi <;> cases il <;> cases ih <;> (try simp only [validR, singleR, oeqB]) <;> hs_rank <;> intro lv s m <;>
      hs_omega

theorem valid_maxOff (l : RM) (y : VS) (lv : validR l = true) (s : singleR l = false)
    (n : oeqB l.hi (some y) = true) : validR { l with ih := false } = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  cases hi with
  | none => simp [oeqB] at n
  | some w =>
    hs_keys (okeys lo ++ [w.key, y.key])
    revert lv s n
    cases lo <;> cases il <;> cases ih <;> (try simp only [validR, singleR, oeqB]) <;> hs_rank <;> intro lv s n <;>
      hs_omega

theorem valid_below (l : RM) (y : VS) (a : allowsR l y = true) (m : oeqB l.lo (some y) = false) :
    validR { l with hi := some y, ih := false } = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys lo ++ [y.key])
  revert a m
  cases lo <;> cases il <;> (try simp only [validR, allowsR, lowOK, oeqB]) <;> hs_rank <;> intro a m <;> hs_omega

theorem valid_above (l : RM) (y : VS) (a : allowsR l y = true) (n : oeqB l.hi (some y) = false) :
    validR { l with lo := some y, il := false } = true := by
  obtain ⟨lo, hi, il, ih⟩ := l
  hs_keys (okeys hi ++ [y.key])
  revert a n
  cases hi <;> cases ih <;> (try simp only [validR, allowsR, highOK, oeqB, Bool.and_true]) <;>
    hs_rank <;> intro a n <;> hs_omega

/-- The parts `difference/2` makes of a piece are pieces. -/
theorem diffP_parts (x u : CM) (hx : PieceG x) (hu : isPiece u = true) (gu : goodR (toR u)) :
    (∀ f l, diffP x u = .two f l → PieceG f ∧ PieceG l) ∧
      (∀ c, diffP x u = .one c → c ≠ .empty → PieceG c) := by
  obtain ⟨px, ax, vx⟩ := hx
  cases x <;> simp [isPiece] at px <;> cases u <;> simp [isPiece] at hu
  · rename_i w y
    refine ⟨fun f l h => by simp only [diffP] at h; split at h <;> simp at h, fun c h ne => ?_⟩
    simp only [diffP] at h
    split at h
    · simp only [DM.one.injEq] at h; subst h; exact absurd rfl ne
    · simp only [DM.one.injEq] at h; subst h; exact ⟨rfl, ax, vx⟩
  · rename_i w r
    refine ⟨fun f l h => by simp only [diffP] at h; split at h <;> simp at h, fun c h ne => ?_⟩
    simp only [diffP] at h
    split at h
    · simp only [DM.one.injEq] at h; subst h; exact absurd rfl ne
    · simp only [DM.one.injEq] at h; subst h; exact ⟨rfl, ax, vx⟩
  · rename_i l y
    obtain ⟨lc, llo, lhi⟩ := ax
    have hy : bok (some y) := gu.2.2.1
    have lv : validR l = true := vx
    simp only [diffP]
    by_cases a : allowsR l y = true
    · simp only [a, ite_true]
      by_cases s : singleR l = true
      · simp only [s, ite_true]
        exact ⟨fun f l h => by simp at h, fun c h ne => by simp only [DM.one.injEq] at h; exact absurd h.symm ne⟩
      simp only [s, Bool.false_eq_true, ite_false]
      have s' : singleR l = false := by simpa using s
      by_cases m : oeqB l.lo (some y) = true
      · simp only [m, ite_true]
        refine ⟨fun f l h => by simp at h, fun c h _ => ?_⟩
        simp only [DM.one.injEq] at h
        subst h
        refine ⟨rfl, ⟨?_, llo, lhi⟩, valid_minOff l y lv s' m⟩
        obtain ⟨lo, hi, il, ih⟩ := l
        cases lo <;> simp_all [canonR, oeqB]
      simp only [m, Bool.false_eq_true, ite_false]
      have m' : oeqB l.lo (some y) = false := by simpa using m
      by_cases n : oeqB l.hi (some y) = true
      · simp only [n, ite_true]
        refine ⟨fun f l h => by simp at h, fun c h _ => ?_⟩
        simp only [DM.one.injEq] at h
        subst h
        refine ⟨rfl, ⟨?_, llo, lhi⟩, valid_maxOff l y lv s' n⟩
        obtain ⟨lo, hi, il, ih⟩ := l
        cases hi <;> simp_all [canonR, oeqB]
      simp only [n, Bool.false_eq_true, ite_false]
      have n' : oeqB l.hi (some y) = false := by simpa using n
      refine ⟨fun f l' h => ?_, fun c h => by simp at h⟩
      simp only [DM.two.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨lo, hi, il, ih⟩ := l
      refine ⟨⟨rfl, ⟨?_, llo, hy⟩, valid_below _ y a m'⟩, ⟨rfl, ⟨?_, hy, lhi⟩, valid_above _ y a n'⟩⟩
      · simp only [canonR, Bool.and_eq_true] at lc ⊢; simp [lc.1]
      · simp only [canonR, Bool.and_eq_true] at lc ⊢; simp [lc.2]
    · simp only [a, Bool.false_eq_true, ite_false]
      refine ⟨fun f l h => by simp at h, fun c h _ => ?_⟩
      simp only [DM.one.injEq] at h
      subst h
      exact ⟨rfl, ⟨lc, llo, lhi⟩, vx⟩
  · rename_i l r
    have gl : goodR l := ⟨vx, ax⟩
    have gr : goodR r := gu
    simp only [diffP]
    by_cases an : anyR l r = true
    · have s : slower l r = false := by simp only [anyR, Bool.and_eq_true, Bool.not_eq_eq_eq_not] at an; simpa using an.2
      obtain ⟨b, hb⟩ := before_some l r
      obtain ⟨a, ha⟩ := after_some l r
      have hd : diffR l r = some (joinD b a) := by simp [diffR, an, hb, ha]
      simp only [hd, Option.getD_some]
      have pb : ∀ c, b = some c → PieceG c := fun c e => by
        subst e; exact part_pieceG (before_part l r gl gr s c hb).1
      have pa : ∀ c, a = some c → PieceG c := fun c e => by
        subst e; exact part_pieceG (after_part l r gl gr c ha).1
      cases b <;> cases a <;> simp only [joinD]
      · exact ⟨fun f l h => by simp at h, fun c h ne => by simp only [DM.one.injEq] at h; exact absurd h.symm ne⟩
      · rename_i c; exact ⟨fun f l h => by simp at h, fun c' h _ => by simp only [DM.one.injEq] at h; subst h; exact pa c rfl⟩
      · rename_i c; exact ⟨fun f l h => by simp at h, fun c' h _ => by simp only [DM.one.injEq] at h; subst h; exact pb c rfl⟩
      · rename_i c c'
        refine ⟨fun f l h => ?_, fun c h => by simp at h⟩
        simp only [DM.two.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨pb _ rfl, pa _ rfl⟩
    · have hd : diffR l r = some (.one (.range l)) := by simp [diffR, an]
      simp only [hd, Option.getD_some]
      refine ⟨fun f l h => by simp at h, fun c h _ => ?_⟩
      simp only [DM.one.injEq] at h
      subst h
      exact ⟨rfl, ax, vx⟩

theorem rw_sem : ∀ (us : List CM) (x : CM) (acc : List CM), (∀ u ∈ us, PieceOK u) → ChainA us →
    PieceG x → (∀ c ∈ acc, AccOK c) →
    (∀ c ∈ (rwRun us x acc).2, AccOK c) ∧
      ∀ v, anyC ((rwRun us x acc).1 :: (rwRun us x acc).2) v = (anyC acc v || (allowsC x v && !anyC us v))
  | [], x, acc, _, _, _, ok => by
    refine ⟨ok, fun v => ?_⟩
    simp [rwRun, anyC, Bool.or_comm]
  | u :: us, x, acc, oks, chain, hx, ok => by
    have ou := oks u List.mem_cons_self
    have hu := pieceOK_isPiece ou
    have oks' : ∀ p ∈ us, PieceOK p := fun p hp => oks p (List.mem_cons_of_mem _ hp)
    have chain' := chain_tail chain
    by_cases h1 : slowerC u x = true
    · simp only [rwRun, h1, ite_true]
      obtain ⟨iok, ihs⟩ := rw_sem us x acc oks' chain' hx ok
      refine ⟨iok, fun v => ?_⟩
      rw [ihs v, anyC_cons]
      have d := slowerC_disjoint u x hu hx.1 h1 v
      revert d
      cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;> simp
    simp only [rwRun, h1, Bool.false_eq_true, ite_false]
    by_cases h2 : slowerC x u = true
    · simp only [h2, ite_true]
      refine ⟨ok, fun v => ?_⟩
      have gap' : (allowsC x v && anyC (u :: us) v) = false := by
        cases hxv : allowsC x v
        · rfl
        · rw [← allows_toR' x hx.1 v] at hxv
          have hi : highOK (toR x).hi (toR x).ih v = true := by simp [allowsR] at hxv; exact hxv.2
          have lo := disjoint (toR x) (toR u) v (slowerC_toR' x u hx.1 hu h2)
          simp only [hi, Bool.true_and] at lo
          simp [union_below u us oks chain v lo]
      rw [anyC_cons, anyC_cons]
      rw [anyC_cons] at gap'
      revert gap'
      cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;> simp
    simp only [h2, Bool.false_eq_true, ite_false]
    have model := diffP_model x u hx.1 hu hx.2.1
    have parts := diffP_parts x u hx hu (good_toR u ou)
    generalize hd : diffP x u = d at model parts
    rcases d with c | ⟨f, l⟩
    · by_cases e : c = .empty
      · subst e
        refine ⟨ok, fun v => ?_⟩
        have m : (allowsC x v && !allowsC u v) = false := (model v).symm
        have e : allowsC .empty v = false := rfl
        rw [anyC_cons, anyC_cons, e, Bool.false_or]
        revert m
        cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;> simp
      · have pc := parts.2 c rfl e
        split
        · rename_i heq; simp at heq
        · rename_i heq; simp only [DM.one.injEq] at heq; exact absurd heq e
        rename_i c' _ heq
        simp only [DM.one.injEq] at heq
        subst heq
        obtain ⟨iok, ihs⟩ := rw_sem us c acc oks' chain' pc ok
        refine ⟨iok, fun v => ?_⟩
        rw [ihs v, anyC_cons]
        have := model v
        simp only [allowsD] at this
        rw [this]
        cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;> simp
    · obtain ⟨pf, pl⟩ := parts.1 f l rfl
      obtain ⟨iok, ihs⟩ := rw_sem us l (f :: acc) oks' chain' pl
        (fun c hc => by rcases List.mem_cons.mp hc with rfl | hc; exact pf.2.1; exact ok c hc)
      refine ⟨iok, fun v => ?_⟩
      rw [ihs v, anyC_cons, anyC_cons]
      have m := model v
      simp only [allowsD] at m
      have fb : (allowsC f v && anyC us v) = false := by
        cases hf : allowsC f v
        · rfl
        · have lo := two_first_below x u f l hx.1 hu hd v hf
          have := union_below u us oks chain v lo
          rw [anyC_cons] at this
          simp only [Bool.or_eq_false_iff] at this
          simp [this.2]
      revert m fb
      cases allowsC u v <;> cases allowsC x v <;> cases anyC us v <;> cases anyC acc v <;>
        cases allowsC f v <;> cases allowsC l v <;> simp

theorem rw_acc (l : RM) (gl : goodR l) (ps : List CM) (oks : ∀ u ∈ ps, PieceOK u) (chain : ChainA ps) :
    ∀ c ∈ (rwRun ps (.range l) []).2, AccOK c :=
  (rw_sem ps (.range l) [] oks chain ⟨rfl, ⟨gl.2.1, gl.2.2.1, gl.2.2.2⟩, gl.1⟩ (by simp)).1

theorem allows_rwFinal (l : RM) (gl : goodR l) (ps : List CM) (oks : ∀ u ∈ ps, PieceOK u) (chain : ChainA ps)
    (v : VS) : allowsG (rwFinal (rwRun ps (.range l) [])) v = (allowsR l v && !anyC ps v) := by
  have hs := (rw_sem ps (.range l) [] oks chain ⟨rfl, ⟨gl.2.1, gl.2.2.1, gl.2.2.2⟩, gl.1⟩ (by simp)).2 v
  generalize rwRun ps (.range l) [] = st at hs
  obtain ⟨x, acc⟩ := st
  have e0 : anyC [] v = false := rfl
  rw [e0, Bool.false_or, allowsC_range] at hs
  rw [← hs]
  cases x with
  | empty =>
    simp only [rwFinal]
    rw [allows_fromL, anyC_reverse, anyC_cons]
    rfl
  | _ =>
    cases acc with
    | nil => simp only [rwFinal, allowsG]; rw [anyC_cons, e0, Bool.or_false]
    | cons a rest => simp only [rwFinal, allowsG]; rw [anyC_reverse]

/-! ### The clauses of `difference/2` -/

open Elixir.HexSolver in
theorem diff_empty_code (D D' : Dispatcher) (hD : D.inner = some D') (t : Term) :
    Constraint.«difference/2» D CM.empty.term t = .ok CM.empty.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps

open Elixir.HexSolver in
theorem diff_range_empty_code (D D' : Dispatcher) (hD : D.inner = some D') (l : RM) :
    Constraint.«difference/2» D l.term CM.empty.term = .ok l.term := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps
  simp

open Elixir.HexSolver in
theorem diff_union_code (D D' : Dispatcher) (hD : D.inner = some D') (ps : List CM) (t : Term) :
    Constraint.«difference/2» D (unionL ps) t =
      (do
        let a ← Constraint.«to_ranges/1» D' (unionL ps)
        let b ← Constraint.«to_ranges/1» D' t
        Constraint.«do_difference/3» D' a b .nil) := by
  obtain ⟨_, _, _, inner, _, _⟩ := D
  simp only at hD
  subst hD
  rw [Constraint.«difference/2».eq_def]
  hs_maps
  simp

/-! ### `difference/2` -/

/-- A result of `difference/2` on two pieces as a constraint. -/
def dmG : DM → GM
  | .one c => .one c
  | .two a b => .union [a, b]

theorem dmG_term (d : DM) : (dmG d).term = d.term := by
  cases d <;> rfl

theorem allows_dmG (d : DM) (v : VS) : allowsG (dmG d) v = allowsD d v := by
  cases d <;> simp [dmG, allowsG, allowsD, anyC]

theorem pieceG_range (r : RM) (g : goodR r) : PieceG (.range r) := ⟨rfl, ⟨g.2.1, g.2.2.1, g.2.2.2⟩, g.1⟩

theorem toR_range_map (rs : List RM) : (rs.map CM.range).map toR = rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, ih]; rfl

theorem term_range_map (rs : List RM) : (rs.map CM.range).map CM.term = rs.map RM.term := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp only [List.map_cons, ih]

theorem anyC_range_map (rs : List RM) (v : VS) : anyC (rs.map CM.range) v = allowsL rs v := by
  induction rs with
  | nil => rfl
  | cons r rs ih => rw [List.map_cons, anyC_cons, ih, allowsL_cons]; rfl

theorem lok_ranges (rs : List RM) (good : ∀ r ∈ rs, goodR r) (sorted : SortedR rs) : LOK (rs.map CM.range) := by
  match rs, good, sorted with
  | [], _, _ => trivial
  | r :: rest, good, sorted =>
    refine ⟨pieceG_range r (good r List.mem_cons_self), fun v hv => ?_, ?_, ?_⟩
    · rw [anyC_range_map]
      exact chain_below r rest sorted (fun s hs => (good s (List.mem_cons_of_mem _ hs)).1) v hv
    · rw [toR_range_map]; exact sorted_tail sorted
    · intro y hy
      obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hy
      exact pieceG_range s (good s (List.mem_cons_of_mem _ hs))

open Elixir.HexSolver in
theorem difference_union_gm (ps : List CM) (hp : UnionOK ps) (b : GM) (hb : ValidG b) (n : Nat) :
    ∃ g : GM, Constraint.«difference/2» (DT (n + (ps.length + (toRs b).length) + 3)) (unionL ps) b.term =
      .ok g.term ∧ ∀ v, allowsG g v = (anyC ps v && !allowsG b v) := by
  obtain ⟨gp, sp, ap⟩ := toRs_good (.union ps) hp
  obtain ⟨gb, sb, ab⟩ := toRs_good b hb
  have k : ((ps.map toR).map CM.range).length + (toRs b).length ≤ ps.length + (toRs b).length := by simp
  obtain ⟨g, hg, ag⟩ := do_difference_spec _ _ (toRs b) [] k (lok_ranges _ gp sp) gb sb (by simp) n
  refine ⟨g, ?_, fun v => ?_⟩
  · rw [diff_union_code _ _ (ofTable_inner _ _), to_ranges_code _ (.union ps) hp, to_ranges_code _ b hb]
    rw [term_range_map] at hg
    exact hg
  · rw [ag, ab, anyC_range_map]
    have := ap v
    simp only [toRs] at this
    simp [anyC, this, allowsG]

/-- A version minus a constraint. -/
theorem allows_version_minus (g : GM) (x v : VS) :
    allowsG (if allowsG g x then .one .empty else .one (.ver x)) v = ((vc x v == .eq) && !allowsG g v) := by
  by_cases e : vc x v = .eq
  · rw [← allowsG_congr g x v e]
    cases allowsG g x <;> simp [allowsG, allowsC, e]
  · have f : (vc x v == .eq) = false := by simpa using e
    cases allowsG g x <;> simp [allowsG, allowsC, f]

open Elixir.HexSolver in
/-- `difference/2` on two constraints, from some call depth on. -/
theorem difference_gm (a b : GM) (ha : ValidG a) (hb : ValidG b) :
    ∃ K, ∀ n, ∃ g : GM, Constraint.«difference/2» (DT (n + K)) a.term b.term = .ok g.term ∧
      ∀ v, allowsG g v = (allowsG a v && !allowsG b v) := by
  match a, ha, b, hb with
  | .one .empty, _, b, _ =>
    exact ⟨1, fun n => ⟨.one .empty, diff_empty_code _ _ (ofTable_inner _ _) _, fun v => rfl⟩⟩
  | .one (.ver x), _, b, _ =>
    refine ⟨2, fun n => ⟨if allowsG b x then .one .empty else .one (.ver x), ?_,
      fun v => allows_version_minus b x v⟩⟩
    rw [diff_ver_code (DT (n + 2)) (DT (n + 1)) (ofTable_inner _ _) x b.term (allowsG b x) (allowsG_code n b x)]
    cases allowsG b x <;> rfl
  | .one .any, ha, _, _ => exact ha.elim
  | .one (.range l), _, .one .empty, _ =>
    exact ⟨1, fun n => ⟨.one (.range l), diff_range_empty_code _ _ (ofTable_inner _ _) l,
      fun v => by simp [allowsG, allowsC]⟩⟩
  | .one (.range l), gl, .one (.ver y), _ =>
    refine ⟨1, fun n => ⟨dmG (diffP (.range l) (.ver y)), ?_, fun v => ?_⟩⟩
    · rw [dmG_term]
      exact diff_piece_code _ _ (ofTable_inner _ _) (.range l) (.ver y) rfl rfl
    · rw [allows_dmG, diffP_model (.range l) _ rfl rfl ⟨gl.2.1, gl.2.2.1, gl.2.2.2⟩]
      rfl
  | .one (.range l), gl, .one (.range r), _ =>
    refine ⟨1, fun n => ⟨dmG (diffP (.range l) (.range r)), ?_, fun v => ?_⟩⟩
    · rw [dmG_term]
      exact diff_piece_code _ _ (ofTable_inner _ _) (.range l) (.range r) rfl rfl
    · rw [allows_dmG, diffP_model (.range l) _ rfl rfl ⟨gl.2.1, gl.2.2.1, gl.2.2.2⟩]
      rfl
  | .one (.range l), _, .one .any, hb => exact hb.elim
  | .one (.range l), gl, .union ps, ⟨_, oks, chain⟩ =>
    refine ⟨3, fun n => ⟨rwFinal (rwRun ps (.range l) []), ?_, fun v => ?_⟩⟩
    · exact diff_range_union_code _ _ (ofTable_inner _ _) (n + 2) rfl l ps _ _ (rw_acc l gl ps oks chain)
        (reduce_while_code n ps (.range l) (fun u hu => pieceOK_isPiece (oks u hu)) rfl)
    · rw [allows_rwFinal l gl ps oks chain v]
      rfl
  | .union ps, hp, b, hb =>
    refine ⟨ps.length + (toRs b).length + 3, fun n => ?_⟩
    obtain ⟨g, hg, ag⟩ := difference_union_gm ps hp b hb n
    refine ⟨g, ?_, ag⟩
    rw [show n + (ps.length + (toRs b).length + 3) = n + (ps.length + (toRs b).length) + 3 by omega]
    exact hg

theorem difference_allows_any (left right version : Term)
    (requires : «difference_allows_any:requires/3» left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_allows_any:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  simp only [«difference_allows_any:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw⟩ := version_vs hv
  obtain ⟨K, hK⟩ := difference_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, ag⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «difference_allows_any:ensures/3», ha, hb, hw, bind, Except.bind, hg,
    allowsG_code, ag, not_boolT, andAlso_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

end HexSolverLaws
