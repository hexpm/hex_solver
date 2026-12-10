module

public import Lynx
public import HexSolverLaws.CompareAll
public import Elixir.HexSolver.ConstraintLawsTest

set_option warningAsError true

@[expose] public section

open Lynx

/-!
The laws of the constraint group, and the lemmas about the helpers only these
laws call. The lemmas about the constraint functions are in `constraint/postlude`,
which other groups load too: a postlude may only mention what its group's laws
reach.
-/

namespace HexSolverLaws

open Elixir.HexSolver.ConstraintLawsTest Elixir.HexSolverLaws.Constraints

theorem opposite_code (o : Ordering) : «opposite/1» (ordAtom o) = .ok (ordAtom o.swap) := by
  cases o <;> rfl

theorem touch_test_code (l r : RM) : «edges_touch?/2» l.term r.term = .ok (boolT (touchR l r)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  obtain ⟨lo', hi', il', ih'⟩ := r
  simp only [«edges_touch?/2»]
  hs_maps
  cases hi <;> cases lo' <;> cases lo <;> cases hi' <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> hs_bool <;>
    (try simp only [touchR, touchHi, touchLo, vc, VS.key]) <;> hs_ord <;> simp

theorem edge_code (l : RM) (x : VS) :
    «edge?/2» l.term x.term = .ok (boolT (exB (bterm l.lo) x.term || exB (bterm l.hi) x.term)) := by
  obtain ⟨lo, hi, il, ih⟩ := l
  simp only [«edge?/2»]
  hs_maps
  simp only [exact_code, orElse_ok_boolT]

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

theorem valid_parts_one (c : CM) : «valid_parts?/1» (DM.one c).term = «valid_part?/1» c.term := by
  cases c <;> simp only [«valid_parts?/1», DM.term] <;> (try hs_maps) <;> rfl

open Elixir.HexSolver.Constraints in
theorem valid_parts_two (a b : CM) :
    «valid_parts?/1» (DM.two a b).term =
      Except.andAlso (Except.andAlso («valid_part?/1» a.term) («valid_part?/1» b.term) true)
        (Range.«strictly_lower?/2» a.term b.term) true := by
  simp only [DM.term, «valid_parts?/1», Term.list]
  hs_maps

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

theorem some_allows_code (D : Dispatcher) (v : VS) :
    ∀ (ps : List CM) (t : Term), «constraints/1» t = .ok (Term.list (ps.map CM.term)) →
      «some_allows?/2» D t v.term = .ok (boolT (anyC ps v))
  | [], t, h => by
    match t with
    | .nil => rfl
    | .cons a rest =>
      rw [constraints_cons] at h
      cases h1 : «constraint/1» a <;> cases h2 : «constraints/1» rest <;> simp [h1, h2, bind, Except.bind] at h
    | .integer _ | .float _ | .atom _ | .reference _ | .function _ _ _ _ _ | .pid _ | .tuple _ | .map _
    | .bitstring _ _ _ => simp [«constraints/1»] at h
  | p :: ps, t, h => by
    match t with
    | .nil => simp [«constraints/1»] at h
    | .cons a rest =>
      rw [constraints_cons] at h
      cases h1 : «constraint/1» a <;> cases h2 : «constraints/1» rest <;> simp [h1, h2, bind, Except.bind] at h
      obtain ⟨rfl, e⟩ := h
      rw [«some_allows?/2».eq_def]
      simp only [h1, bind, Except.bind, constraint_allows_code, some_allows_code D v ps rest (by rw [h2, e])]
      simp [anyC, orElse_ok_boolT]
    | .integer _ | .float _ | .atom _ | .reference _ | .function _ _ _ _ _ | .pid _ | .tuple _ | .map _
    | .bitstring _ _ _ => simp [«constraints/1»] at h

theorem valid_range_code (D : Dispatcher) (r : RM) (rk : r.ok) :
    «valid_range?/1» D r.term = .ok (boolT (ceq (normR r) (.range r))) := by
  simp only [«valid_range?/1», normalize_code D r rk.1 rk.2, bind, Except.bind]
  exact ceq_code (normR r) (.range r)

theorem valid_canon_code (D : Dispatcher) (r : RM) (h : goodR r) : «valid_range?/1» D r.term = .ok Term.true := by
  rw [valid_range_code D r h.2, (canon_ceq r h.2).mpr h.1]
  rfl

theorem valid_piece_code (D : Dispatcher) (c : CM) (h : PieceOK c) : «valid_piece?/1» D c.term = .ok Term.true := by
  cases c with
  | ver w => simp [«valid_piece?/1», Term.getMapKeys]
  | range r =>
    obtain ⟨g, b⟩ := h
    have v := valid_canon_code D r g
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    simp only [«valid_piece?/1»]
    hs_maps
    rw [v]
    cases lo <;> cases hi <;> simp at b <;> (try simp only [bterm, VS.term]) <;> hs_vers <;> rfl
  | empty => exact h.elim
  | any => exact h.elim

theorem valid_pieces_code (D : Dispatcher) : ∀ (ps : List CM), ps ≠ [] → (∀ p ∈ ps, PieceOK p) → ChainA ps →
    «valid_pieces?/1» D (Term.list (ps.map CM.term)) = .ok Term.true
  | [], h, _, _ => absurd rfl h
  | [p], _, oks, _ => by
    simp only [List.map_cons, List.map_nil, Term.list, «valid_pieces?/1»]
    exact valid_piece_code D p (oks p List.mem_cons_self)
  | p :: q :: rest, _, oks, ⟨⟨s, a⟩, chain⟩ => by
    have op := oks p List.mem_cons_self
    have oq := oks q (by simp)
    have tail := valid_pieces_code D (q :: rest) (by simp) (fun x hx => oks x (List.mem_cons_of_mem _ hx)) chain
    simp only [List.map_cons] at tail ⊢
    rw [«valid_pieces?/1».eq_def]
    simp only [Term.list] at tail ⊢
    rw [valid_piece_code D p op, tail, apart_code D p q op oq, s, a]
    rfl

theorem valid_ok (D : Dispatcher) (g : GM) (h : ValidO g) : «valid?/1» D g.term = .ok Term.true := by
  rcases h with h | rfl
  · cases g with
    | one c =>
      cases c with
      | empty => simp [«valid?/1», Term.getMapKeys]
      | ver w => simp [«valid?/1», Term.getMapKeys]
      | range r =>
        have v := valid_canon_code D r h
        simpa [«valid?/1», Term.getMapKeys] using v
      | any => exact h.elim
    | union ps =>
      obtain ⟨hl, oks, chain⟩ := h
      match ps, hl, oks, chain with
      | p :: q :: rest, _, oks, chain =>
        have := valid_pieces_code D (p :: q :: rest) (by simp) oks chain
        simpa [«valid?/1», Term.getMapKeys] using this
  · have v : «valid_range?/1» D CM.any.term = .ok Term.true := by
      simp only [«valid_range?/1», normalize_any_code D, bind, Except.bind]
      rfl
    simpa [«valid?/1», Term.getMapKeys] using v

theorem next_code (m : VS) (hm : VOK m) : «next/1» m.term = .ok (nextV m).term := by
  obtain ⟨a, b, c, p⟩ := m
  obtain ⟨-, -, -, hp⟩ := hm
  simp only at hp
  obtain ⟨l, rfl⟩ := pre_list hp
  cases l with
  | nil =>
    simp only [«next/1», VS.term, ver, Term.list]
    hs_maps
    simp [nextV_nil]
  | cons x xs =>
    have := app_list (x :: xs) [.integer 0]
    simp only [«next/1», VS.term, ver] at this ⊢
    hs_maps
    simp only [this]
    rw [nextV_cons, ← Term.list_cons, snoc0_list]

theorem piece_witness_code (c : CM) (hc : AccOK c ∨ c = .empty) :
    «piece_witness/1» c.term = .ok (witC c).term := by
  cases c with
  | ver w =>
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [«piece_witness/1», CM.term, VS.term, ver, witC]
    hs_maps
  | range r =>
    have rk : r.ok := by rcases hc with h | h; exact h; cases h
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    cases lo with
    | none =>
      cases alt <;> simp only [«piece_witness/1», CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        Bool.false_eq_true, ↓reduceIte, witC, loWit] <;> hs_maps <;> rfl
    | some m =>
      have hm : VOK m := rk.1
      have nc := next_code m hm
      obtain ⟨m1, m2, m3, m4⟩ := m
      cases il <;> cases alt <;> simp only [«piece_witness/1», CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        Bool.false_eq_true, ↓reduceIte, witC, loWit, VS.term, ver] at nc ⊢ <;> hs_maps <;> first | exact nc | rfl
  | empty => simp [«piece_witness/1», Term.getMapKeys, witC, minV, Term.list]
  | any => simp [«piece_witness/1», Term.getMapKeys, witC, minV, Term.list]

theorem witness_code (g : GM) (hg : ValidO g) : «witness/1» g.term = .ok (witG g).term := by
  rcases hg with hg | rfl
  · match g, hg with
    | .one .empty, _ =>
      simp only [«witness/1», GM.term, CM.term]
      hs_maps
      exact piece_witness_code .empty (.inr rfl)
    | .one (.ver w), hw =>
      have := piece_witness_code (.ver w) (.inl hw)
      obtain ⟨w1, w2, w3, w4⟩ := w
      simp only [«witness/1», GM.term, CM.term, VS.term, ver] at this ⊢
      hs_maps
      exact this
    | .one (.range r), hr =>
      have := piece_witness_code (.range r) (.inl hr.2)
      obtain ⟨lo, hi, il, ih, alt⟩ := r
      cases alt <;> simp only [«witness/1», GM.term, CM.term, RM.term, RM.entries, RM.stdEntries,
        Bool.false_eq_true, ↓reduceIte] at this ⊢ <;> hs_maps <;> exact this
    | .one .any, h => exact h.elim
    | .union ps, ⟨hl, oks, _⟩ =>
      match ps, hl, oks with
      | p :: q :: rest, _, oks =>
        have := piece_witness_code p (.inl (canonP_acc (pieceOK_canonP (oks p List.mem_cons_self))))
        simp only [«witness/1», GM.term, unionL, List.map_cons]
        hs_maps
        exact this
  · simp only [«witness/1», GM.term, CM.term]
    hs_maps
    exact piece_witness_code .any (.inl trivial)

theorem gap_after_code (c : CM) (hc : CanonP c) (hh : (toR c).hi.isSome = true) :
    «gap_after/1» c.term = .ok (gapA c).term := by
  cases c with
  | ver w =>
    have := next_code w hc
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [«gap_after/1», CM.term, VS.term, ver, gapA] at this ⊢
    hs_maps
    exact this
  | range r =>
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    simp only [toR] at hh
    cases hi with
    | none => simp at hh
    | some h =>
      have nc := next_code h hc.2.2
      obtain ⟨h1, h2, h3, h4⟩ := h
      cases ih <;> cases alt <;>
        simp only [«gap_after/1», CM.term, RM.term, RM.entries, RM.stdEntries, bterm, VS.term, ver, gapA,
          Bool.false_eq_true, ↓reduceIte] at nc ⊢ <;> hs_maps <;> first | exact nc | rfl
  | _ => exact hc.elim

theorem gap_code (g : GM) (hg : ValidG g) (na : anyQ g = false) : «gap/1» g.term = .ok (gapG g).term := by
  match g, hg with
  | .one .empty, _ => rfl
  | .one (.ver w), hw =>
    have := next_code w hw
    obtain ⟨w1, w2, w3, w4⟩ := w
    simp only [«gap/1», GM.term, CM.term, VS.term, ver, gapG] at this ⊢
    hs_maps
    exact this
  | .one (.range r), hr =>
    obtain ⟨lo, hi, il, ih, alt⟩ := r
    cases lo with
    | none =>
      have ga := gap_after_code (.range ⟨none, hi, il, ih, alt⟩) hr (by
        cases hi <;> simp_all [anyQ, toR])
      cases alt <;> simp only [«gap/1», GM.term, CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        Bool.false_eq_true, ↓reduceIte, gapG] at ga ⊢ <;> hs_maps <;> exact ga
    | some m =>
      obtain ⟨m1, m2, m3, m4⟩ := m
      cases il <;> cases alt <;> simp only [«gap/1», GM.term, CM.term, RM.term, RM.entries, RM.stdEntries, bterm,
        VS.term, ver, Bool.false_eq_true, ↓reduceIte, gapG] <;> hs_maps <;> rfl
  | .one .any, h => exact h.elim
  | .union ps, ⟨hl, oks, chain⟩ =>
    match ps, hl, oks, chain with
    | p :: q :: rest, _, oks, ⟨a, _⟩ =>
      have cp := pieceOK_canonP (oks p List.mem_cons_self)
      have cq := pieceOK_canonP (oks q (by simp))
      obtain ⟨gg, hgg, bl, -⟩ := (apart_gap p q cp cq).mp a
      obtain ⟨h, eh, -⟩ := canon_hi cp hgg bl
      have := gap_after_code p cp (by simp [eh])
      simp only [«gap/1», GM.term, unionL, List.map_cons, gapG]
      hs_maps
      exact this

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

open Elixir.HexSolver.Constraints in
theorem union_range_allows (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_range_allows:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_range_allows:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_range_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, hv⟩, meet⟩ := requires
  obtain ⟨l, hl, lv, lk, -⟩ := range_rm hl
  obtain ⟨r, hr, rv, rk, -⟩ := range_rm hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  simp only [hl, hr, bind, Except.bind, any_code, touch_test_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at meet
  have meet' : (anyR l r || touchS l r) = true := by
    simp only [touchS, Bool.or_eq_true] at meet ⊢; rcases meet with h | h <;> simp [h]
  refine from_depth_one fun n => ?_
  have ca := allows_code (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) (unionR l r) w
  rw [union_model l r w wk lk rk lv rv meet'] at ca
  simp only [Lynx.apply_eq, «union_range_allows:ensures/3», hl, hr, hw, bind, Except.bind,
    union_code _ l r lk rk meet',
    ca, allows_code, orElse_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

open Elixir.HexSolver.Constraints in
theorem union_range_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_range_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_range_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_range_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, meet⟩ := requires
  obtain ⟨l, hl, lv, lk, -⟩ := range_rm hl
  obtain ⟨r, hr, rv, rk, -⟩ := range_rm hr
  simp only [hl, hr, bind, Except.bind, any_code, touch_test_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at meet
  have meet' : (anyR l r || touchS l r) = true := by
    simp only [touchS, Bool.or_eq_true] at meet ⊢; rcases meet with h | h <;> simp [h]
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «union_range_valid:ensures/2», hl, hr, bind, Except.bind, union_code _ l r lk rk meet',
    valid_code, unionR_valid l r lv rv]
  rfl

open Elixir.HexSolver.Constraints in
theorem union_version_allows (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_version_allows:requires/3» Erlang.program.fun_table depth left right version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_version_allows:ensures/3» Erlang.program.fun_table depth left right version = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_version_allows:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hx⟩, hv⟩, near⟩ := requires
  obtain ⟨l, hl, lv, lk, -⟩ := range_rm hl
  obtain ⟨x, hx, -⟩ := version_vs hx
  obtain ⟨w, hw, wk⟩ := version_vs hv
  simp only [hl, hx, bind, Except.bind, allows_code, edge_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at near
  refine from_depth_one fun n => ?_
  obtain ⟨t, ht, ta, -⟩ := union_version_model (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) l x w lk wk lv
    near
  simp only [Lynx.apply_eq, «union_version_allows:ensures/3», hl, hx, hw, bind, Except.bind, ht, ta, allows_code,
    elixir_compare, ordAtom_eq_eq, orElse_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

open Elixir.HexSolver.Constraints in
theorem union_version_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_version_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_version_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_version_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, cl⟩, hx⟩, near⟩ := requires
  obtain ⟨l, hl, lv, lk, -, lc⟩ := range_canon hl cl
  obtain ⟨x, hx, xk⟩ := version_vs hx
  simp only [hl, hx, bind, Except.bind, allows_code, edge_code, orElse_ok_boolT, Except.ok.injEq,
    boolT_true_iff] at near
  refine from_depth_one fun n => ?_
  obtain ⟨t, ht, -, tt⟩ := union_version_model (Dispatcher.ofTable Erlang.program.fun_table (n + 1)) l x x lk xk lv
    near
  simp only [Lynx.apply_eq, «union_version_valid:ensures/2», hl, hx, bind, Except.bind, ht]
  rcases tt with rfl | rfl | rfl
  · rw [valid_code, lv]; rfl
  · obtain ⟨y, e, yv⟩ := closed_valid l { l with il := true } lc lk lk
      (fun v h => by simp only [allowsR, Bool.and_eq_true] at h ⊢; exact ⟨lowOK_incl h.1, h.2⟩)
    rw [e]; show Range.«valid?/1» y.term = _; rw [valid_code, yv]; rfl
  · obtain ⟨y, e, yv⟩ := closed_valid l { l with ih := true } lc lk lk
      (fun v h => by simp only [allowsR, Bool.and_eq_true] at h ⊢; exact ⟨h.1, highOK_incl' h.2⟩)
    rw [e]; show Range.«valid?/1» y.term = _; rw [valid_code, yv]; rfl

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

theorem union_pieces_allows (pieces version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_pieces_allows:requires/2» Erlang.program.fun_table depth pieces version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_pieces_allows:ensures/2» Erlang.program.fun_table depth pieces version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_pieces_allows:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hu, hv⟩ := requires
  obtain ⟨ps, hc, hps, -⟩ := union_spec hu
  obtain ⟨w, hw, -⟩ := version_vs hv
  refine from_depth_one fun n => ?_
  simp only [Lynx.apply_eq, «union_pieces_allows:ensures/2», hc, hw, bind, Except.bind, allows_unionL,
    some_allows_code _ w ps pieces hps, boolT_eq_boolT, beq_self_eq_true]
  rfl

/-- The lists `constraints?/1` accepts, built by `constraints/1`. -/
theorem constraints_list_spec {D : Dispatcher} : ∀ {t : Term}, «constraints?/1» D t = .ok Term.true →
    ∃ gs : List GM, «constraints/1» t = .ok (Term.list (gs.map GM.term)) ∧ ∀ g ∈ gs, ValidG g := by
  intro t ht
  induction t using «constraints?/1».induct with
  | case1 => exact ⟨[], by simp [«constraints/1»], by simp⟩
  | case2 value rest ih =>
    rw [«constraints?/1».eq_def] at ht
    simp only [Term.«true», Except.andAlso_eq_true] at ht
    obtain ⟨hv, hr⟩ := ht
    obtain ⟨g, hg, vg⟩ := constraint_spec hv
    obtain ⟨gs, hgs, vgs⟩ := ih hr
    refine ⟨g :: gs, ?_, ?_⟩
    · rw [constraints_cons, hg]
      simp only [bind, Except.bind]
      rw [hgs]
      rfl
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact vg
      · exact vgs x hx
  | case3 t n1 n2 =>
    rw [«constraints?/1».eq_def] at ht
    split at ht
    · exact absurd rfl n1
    · exact absurd rfl (n2 _ _)
    · simp at ht

/-- `Enum.any?/2` with the function value of `union_list_allows`, which calls `allows?/2`
on each constraint two levels of call depth down. -/
theorem any_list_allows (n : Nat) (gs : List GM) (v : Term) (w : VS) (hw : «version/1» v = .ok w.term) :
    Elixir.Enum.«any?/2» (DT (n + 2)) (Term.list (gs.map GM.term))
        (.function false "Elixir.HexSolver.ConstraintLawsTest" "-union_list_allows:ensures/2-fun-0-" 1 #[v]) =
      .ok (boolT (gs.any (allowsG · w))) := by
  simp only [Elixir.Enum.«any?/2», is_list_list, Except.guard_eq]
  induction gs with
  | nil => simp [Elixir.Enum.«predicate_list/3»]
  | cons g gs ih =>
    rw [Elixir.Enum.«predicate_list/3».eq_def]
    have f : (DT (n + 2)).pure
        (.function false "Elixir.HexSolver.ConstraintLawsTest" "-union_list_allows:ensures/2-fun-0-" 1 #[v])
        #[g.term] = «-union_list_allows:ensures/2-fun-0-/2» (DT (n + 1)) v g.term := rfl
    simp only [List.map_cons, f, «-union_list_allows:ensures/2-fun-0-/2», hw, bind, Except.bind, allowsG_code]
    cases h : allowsG g w <;>
      simp [h, Term.isMember, Erlang.erlang.«==/2», Erlang.erlang.«not/1»] at ih ⊢ <;>
      exact ih

theorem union_list_allows (list version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_list_allows:requires/2» Erlang.program.fun_table depth list version = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_list_allows:ensures/2» Erlang.program.fun_table depth list version = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_list_allows:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hv⟩ := requires
  obtain ⟨gs, hgs, vgs⟩ := constraints_list_spec hl
  obtain ⟨w, hw, wk⟩ := version_vs hv
  refine ⟨3 * (gs.flatMap flatG).length + 15, fun depth hd => ?_⟩
  obtain ⟨g, hg, ag⟩ := union1_spec gs vgs depth (by omega)
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 2 := ⟨depth - 2, by omega⟩
  simp only [Lynx.apply_eq, «union_list_allows:ensures/2», hgs, hg, hw, bind, Except.bind, pure, Except.pure, allowsG_code,
    any_list_allows m gs version w hw, ag w wk, boolT_eq_boolT, beq_self_eq_true]
  rfl

theorem union_list_valid (list : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_list_valid:requires/1» Erlang.program.fun_table depth list = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_list_valid:ensures/1» Erlang.program.fun_table depth list = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_list_valid:requires/1»] at requires
  obtain ⟨gs, hgs, vgs⟩ := constraints_list_spec requires
  refine ⟨3 * (gs.flatMap flatG).length + 13, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg⟩ := union1_valid gs vgs depth hd
  simp only [Lynx.apply_eq, «union_list_valid:ensures/1», hgs, hg, bind, Except.bind]
  exact valid_ok _ g vg

theorem intersect_allows_any (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_allows_any:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «intersect_allows_any:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «intersect_allows_any:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  obtain ⟨K, hK⟩ := intersect_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, ag⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «intersect_allows_any:ensures/3», ha, hb, hw, bind, Except.bind, hg,
    allowsG_code, ag w wk, andAlso_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

theorem difference_allows_any (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_allows_any:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_allows_any:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «difference_allows_any:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  obtain ⟨K, hK⟩ := difference_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, ag⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «difference_allows_any:ensures/3», ha, hb, hw, bind, Except.bind, hg,
    allowsG_code, ag w wk, not_boolT, andAlso_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

theorem union_allows_any (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_allows_any:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_allows_any:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_allows_any:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  obtain ⟨K, hK⟩ := union_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, ag⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «union_allows_any:ensures/3», ha, hb, hw, bind, Except.bind, hg,
    allowsG_code, ag w wk, orElse_ok_boolT, boolT_eq_boolT, beq_self_eq_true]
  rfl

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

theorem difference_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «difference_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «difference_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K, hK⟩ := difference_valid_gm a b va vb
  refine ⟨K, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  simp only [Lynx.apply_eq, «difference_valid:ensures/2», ha, hb, bind, Except.bind, hg]
  exact valid_ok _ g vg

theorem union_valid (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_valid:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «union_valid:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «union_valid:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K, hK⟩ := union_valid_gm a b va vb
  refine ⟨K, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg⟩ := hK (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  simp only [Lynx.apply_eq, «union_valid:ensures/2», ha, hb, bind, Except.bind, hg]
  exact valid_ok _ g vg

theorem allows_all_difference (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_difference:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_difference:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_all_difference:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K1, h1⟩ := all_gm a b va vb
  obtain ⟨K2, h2⟩ := diff_full b a vb va
  refine ⟨K1 + K2, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg, sg⟩ := h2 (depth - K2)
  rw [show depth - K2 + K2 = depth by omega] at hg
  have ha' := h1 (depth - K1)
  rw [show depth - K1 + K1 = depth by omega] at ha'
  simp only [Lynx.apply_eq, «allows_all_difference:ensures/2», ha, hb, bind, Except.bind, hg, ha']
  rw [semAll_isE a b g vg sg]
  cases e : isE g
  · obtain ⟨s, hs, k⟩ := isE_keys g e
    rw [k]
    split
    · rename_i h; split at h <;> simp at h
    · rename_i v h
      split at h
      · rename_i heq; simp at heq; exact absurd heq hs
      · cases h; rfl
  · rw [isE_one e]
    simp [Term.getMapKeys]

theorem allows_any_intersection (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_intersection:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_intersection:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_any_intersection:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hne⟩ := requires
  obtain ⟨a, ha, va, ea⟩ := constraint_spec_e hl
  obtain ⟨b, hb, vb, eb⟩ := constraint_spec_e hr
  have ne := not_both_empty ea eb hne
  obtain ⟨K, h2⟩ := inter_full a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg, sg⟩ := h2 (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have ha' := any_gm a b va vb ne m
  simp only [Lynx.apply_eq, «allows_any_intersection:ensures/2», ha, hb, bind, Except.bind, hg, ha']
  rw [semAny_isE a b g vg sg]
  cases e : isE g
  · obtain ⟨s, hs, k⟩ := isE_keys g e
    rw [k]
    split
    · rename_i h; split at h <;> simp at h
    · rename_i v h
      split at h
      · rename_i heq; simp at heq; exact absurd heq hs
      · cases h; rfl
  · rw [isE_one e]
    simp [Term.getMapKeys]

theorem allows_all_versions (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_versions:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_versions:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_all_versions:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  obtain ⟨K, h1⟩ := all_gm a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  have ha' := h1 (depth - K)
  rw [show depth - K + K = depth by omega] at ha'
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  have sem := (semAll_iff a b).mp
  simp only [Lynx.apply_eq, «allows_all_versions:ensures/3», ha, hb, hw, bind, Except.bind, ha', allowsG_code]
  cases e1 : semAll a b <;> cases e2 : allowsG b w <;> simp
  rw [sem e1 w wk e2]

theorem allows_any_versions (left right version : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_versions:requires/3» Erlang.program.fun_table depth left right version =
        .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_versions:ensures/3» Erlang.program.fun_table depth left right version =
        .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_any_versions:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hv⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨w, hw, wk⟩ := version_vs hv
  refine from_depth_one fun m => ?_
  simp only [Lynx.apply_eq, «allows_any_versions:ensures/3», ha, hb, hw, bind, Except.bind, allowsG_code]
  cases e1 : allowsG a w <;> cases e2 : allowsG b w <;> simp
  have ne : ¬(isE a = true ∧ isE b = true) := by
    intro ⟨x, _⟩
    rw [isE_one x] at e1
    simp [allowsG, allowsC] at e1
  rw [any_gm a b va vb ne m, (semAny_iff a b).mpr ⟨w, wk, e1, e2⟩]

theorem allows_all_witness (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_witness:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_all_witness:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_all_witness:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K1, h1⟩ := all_gm a b va vb
  obtain ⟨K2, h2⟩ := diff_full b a vb va
  refine ⟨K1 + K2 + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg, sg⟩ := h2 (depth - K2)
  rw [show depth - K2 + K2 = depth by omega] at hg
  have ha' := h1 (depth - K1)
  rw [show depth - K1 + K1 = depth by omega] at ha'
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «allows_all_witness:ensures/2», ha, hb, bind, Except.bind, hg, ha',
    witness_code g vg, allowsG_code]
  cases e : semAll a b
  · have ne : isE g = false := by rw [← semAll_isE a b g vg sg, e]
    obtain ⟨wk, wg⟩ := witness_allows g vg ne
    rw [sg _ wk, Bool.and_eq_true] at wg
    simp [wg.1, wg.2]
  · rfl

theorem allows_any_witness (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_witness:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «allows_any_witness:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «allows_any_witness:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨hl, hr⟩, hne⟩ := requires
  obtain ⟨a, ha, va, ea⟩ := constraint_spec_e hl
  obtain ⟨b, hb, vb, eb⟩ := constraint_spec_e hr
  have ne := not_both_empty ea eb hne
  obtain ⟨K, h2⟩ := inter_full a b va vb
  refine ⟨K + 1, fun depth hd => ?_⟩
  obtain ⟨g, hg, vg, sg⟩ := h2 (depth - K)
  rw [show depth - K + K = depth by omega] at hg
  obtain ⟨m, rfl⟩ : ∃ m, depth = m + 1 := ⟨depth - 1, by omega⟩
  simp only [Lynx.apply_eq, «allows_any_witness:ensures/2», ha, hb, bind, Except.bind, hg,
    any_gm a b va vb ne m, witness_code g vg, allowsG_code]
  cases e : semAny a b
  · rfl
  · have ne' : isE g = false := by
      have := semAny_isE a b g vg sg
      rw [e] at this
      cases h : isE g
      · rfl
      · rw [h] at this; cases this
    obtain ⟨wk, wg⟩ := witness_allows g vg ne'
    rw [sg _ wk, Bool.and_eq_true] at wg
    simp [wg.1, wg.2]

theorem empty_witness (value : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «empty_witness:requires/1» Erlang.program.fun_table depth value = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «empty_witness:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «empty_witness:requires/1»] at requires
  obtain ⟨a, ha, va⟩ := constraint_spec requires
  refine from_depth_one fun m => ?_
  simp only [Lynx.apply_eq, «empty_witness:ensures/1», ha, bind, Except.bind, empty_code,
    witness_code a (.inl va), allowsG_code]
  cases e : isE a
  · rw [(witness_allows a (.inl va) e).2]
    rfl
  · rfl

theorem any_gap (value : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «any_gap:requires/1» Erlang.program.fun_table depth value = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «any_gap:ensures/1» Erlang.program.fun_table depth value = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «any_gap:requires/1»] at requires
  obtain ⟨a, ha, va⟩ := constraint_spec requires
  refine from_depth_one fun m => ?_
  simp only [Lynx.apply_eq, «any_gap:ensures/1», ha, bind, Except.bind, anyQ_code]
  cases e : anyQ a
  · simp only [gap_code a va e, allowsG_code, gap_out a va e]
    rfl
  · rfl

theorem same_versions_equal (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «same_versions_equal:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «same_versions_equal:ensures/2» Erlang.program.fun_table depth left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «same_versions_equal:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨hl, hr⟩ := requires
  obtain ⟨a, ha, va⟩ := constraint_spec hl
  obtain ⟨b, hb, vb⟩ := constraint_spec hr
  obtain ⟨K1, h1⟩ := all_gm a b va vb
  obtain ⟨K2, h2⟩ := all_gm b a vb va
  refine ⟨K1 + K2, fun depth hd => ?_⟩
  have e1 := h1 (depth - K1)
  have e2 := h2 (depth - K2)
  rw [show depth - K1 + K1 = depth by omega] at e1
  rw [show depth - K2 + K2 = depth by omega] at e2
  simp only [Lynx.apply_eq, «same_versions_equal:ensures/2», ha, hb, bind, Except.bind, e1, e2, andAlso_ok_boolT]
  cases s1 : semAll a b <;> cases s2 : semAll b a <;> simp only [Bool.and_false, Bool.and_true]
  · rfl
  · rfl
  · rfl
  · rw [eq_code]
    have same : ∀ v, VOK v → allowsG a v = allowsG b v := by
      intro v hv
      cases e : allowsG a v
      · cases f : allowsG b v
        · rfl
        · rw [(semAll_iff a b).mp s1 v hv f] at e; cases e
      · rw [(semAll_iff b a).mp s2 v hv e]
    simp [unique_gm a b va vb same]

theorem compare_swap_constraints (left right : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «compare_swap_constraints:requires/2» Erlang.program.fun_table depth left right = .ok Term.true) :
    «compare_swap_constraints:ensures/2» left right = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «compare_swap_constraints:requires/2», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨hl, hr⟩, nl⟩, nr⟩ := requires
  obtain ⟨a, ha, va, ea⟩ := constraint_spec_e hl
  obtain ⟨b, hb, vb, eb⟩ := constraint_spec_e hr
  simp only [«compare_swap_constraints:ensures/2», ha, hb, bind, Except.bind,
    compare_gm a b va vb (ne_empty ea nl) (ne_empty eb nr), compare_gm b a vb va (ne_empty eb nr) (ne_empty ea nl),
    opposite_code, ordAtom_eq_ordAtom, ← cmpR_swap, beq_self_eq_true]
  rfl

theorem compare_trans_constraints (first second third : Term)
    (requires : ∃ bound : Nat, ∀ depth : Nat, bound ≤ depth →
      Lynx.apply «compare_trans_constraints:requires/3» Erlang.program.fun_table depth first second third =
        .ok Term.true) :
    «compare_trans_constraints:ensures/3» first second third = .ok Term.true := by
  obtain ⟨_, requires⟩ := at_bound requires
  simp only [Lynx.apply_eq, «compare_trans_constraints:requires/3», Term.«true», Except.andAlso_eq_true] at requires
  obtain ⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, n1⟩, n2⟩, n3⟩ := requires
  obtain ⟨a, ha, va, ea⟩ := constraint_spec_e h1
  obtain ⟨b, hb, vb, eb⟩ := constraint_spec_e h2
  obtain ⟨c, hc, vc', ec⟩ := constraint_spec_e h3
  have na := ne_empty ea n1
  have nb := ne_empty eb n2
  have nc := ne_empty ec n3
  have t := cmpR_trans (toR (firstP a)) (toR (firstP b)) (toR (firstP c))
  simp only [«compare_trans_constraints:ensures/3», ha, hb, hc, bind, Except.bind, compare_gm a b va vb na nb,
    compare_gm b c vb vc' nb nc, compare_gm a c va vc' na nc, ordAtom_ne_gt, ordAtom_eq_eq, andAlso_ok_boolT]
  revert t
  generalize cmpR (toR (firstP a)) (toR (firstP b)) = x
  generalize cmpR (toR (firstP b)) (toR (firstP c)) = y
  generalize cmpR (toR (firstP a)) (toR (firstP c)) = z
  intro t
  cases x <;> cases y <;> cases z <;> simp at t <;> first | rfl | simp [ordAtom, Erlang.erlang.«==/2»]

end HexSolverLaws
