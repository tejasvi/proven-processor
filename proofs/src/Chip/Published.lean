/-
Chip.Published: the finite facts about the stored numbers of the published layers, each confirmed by the kernel, and what follows: every run of the published
eleven layers in exact arithmetic is a run of the named circuit.
-/
import Chip.NetTrace
import Chip.Check.L2
import Chip.Check.L4
import Chip.Check.L8
import Chip.Check.L10
import Chip.Check.L12
import Chip.Check.L14
import Chip.Check.L16
import Chip.Check.L18
import Chip.Check.L20
import Chip.Check.Trans
import Chip.Check.Trans2
import Chip.Check.Made
import Chip.Check.H1
import Chip.Check.H3
import Chip.Check.H5
import Chip.Check.H7
import Chip.Check.H9
import Chip.Check.H11
import Chip.Check.H13
import Chip.Check.H15
import Chip.Check.H17
import Chip.Check.H19

namespace Chip

open Check

theorem data_ok : DataOk where
  trans l h1 h2 := by
    by_cases h : l < 12
    · exact transAll_sound transA l h1 (by omega)
    · exact transAll_sound transB l (by omega) (by omega)
  outs l h1 h2 e := by
    have : l = 2 ∨ l = 4 ∨ l = 6 ∨ l = 8 ∨ l = 10 ∨ l = 12 ∨ l = 14 ∨ l = 16 ∨ l = 18 ∨ l = 20 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [outs2, outs4, rfl, outs8, outs10, outs12, outs14, outs16, outs18, outs20]
  nodes l h1 h2 e := by
    have : l = 2 ∨ l = 4 ∨ l = 6 ∨ l = 8 ∨ l = 10 ∨ l = 12 ∨ l = 14 ∨ l = 16 ∨ l = 18 ∨ l = 20 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [stored2, stored4, rfl, stored8, stored10, stored12, stored14, stored16, stored18, stored20]
  ids l h1 h2 e := by
    have : l = 2 ∨ l = 4 ∨ l = 6 ∨ l = 8 ∨ l = 10 ∨ l = 12 ∨ l = 14 ∨ l = 16 ∨ l = 18 ∨ l = 20 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [ids2, ids4, rfl, ids8, ids10, ids12, ids14, ids16, ids18, ids20]
  back := ⟨clear2, clear2_length⟩
  lev := level_none
  heads l h1 e := by
    have : l = 1 ∨ l = 3 ∨ l = 5 ∨ l = 7 ∨ l = 9 ∨ l = 11 ∨ l = 13 ∨ l = 15 ∨ l = 17 ∨ l = 19 ∨ l = 21 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [chkHeads_sound Check.heads1, chkHeads_sound Check.heads3, chkHeads_sound Check.heads5, chkHeads_sound Check.heads7, chkHeads_sound Check.heads9,
      chkHeads_sound Check.heads11, chkHeads_sound Check.heads13, chkHeads_sound Check.heads15, chkHeads_sound Check.heads17, chkHeads_sound Check.heads19, .nil]
  made l h1 e := by
    have : l = 1 ∨ l = 3 ∨ l = 5 ∨ l = 7 ∨ l = 9 ∨ l = 11 ∨ l = 13 ∨ l = 15 ∨ l = 17 ∨ l = 19 ∨ l = 21 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [made1, made3, made5, made7, made9, made11, made13, made15, made17, made19, rfl]
  tokv v hv h0 := le_of_eq (chkTok_sound tok286 v h0 hv).1
  dest l v h := by
    have ok : ∀ {l' lo n : ℕ}, chkDest l' (fun _ => 4095) lo n = true → lo ≤ v → v < lo + n → l' < 22 → l' % 2 = 1 → 0 < lo → lo + n < 4095 →
        l' < 22 ∧ l' % 2 = 1 ∧ 0 < v ∧ v < 4095 ∧ T0.level v = l' + 1 ∧ T0.own (l' + 1) (T0.slot v) = v ∧ T0.own l' (T0.slot v) = 4095 ∧ 62 ≤ T0.slot v := by
      intro l' lo n hc h1 h2 h3 h4 h5 h6
      obtain ⟨a, b, c, d⟩ := chkDest_sound hc v h1 h2
      exact ⟨h3, h4, by omega, by omega, a, b, c, d⟩
    unfold madeBy at h
    split at h
    · rcases h with h | h
      · exact ok dest1 h.1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      · exact ok dest1' (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact ok dest3 (by omega) (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact ok dest5 h.1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact ok dest9 h.1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact ok dest11 h.1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact ok dest13 h.1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact ok dest17 h.1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact ok dest19 h.1 (by omega) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact absurd h id
  dest7 b hb := by
    obtain ⟨a, b', c, d⟩ := chkDest_sound dest7 (562 + b) (by omega) (by omega)
    exact ⟨a, b', by rw [c]; omega, d⟩
  dest15 i hi := by
    obtain ⟨a, b', c, d⟩ := chkDest_sound dest15 (2689 + i) (by omega) (by omega)
    exact ⟨a, b', by rw [c]; omega, d⟩

/-- Every run of the published layers in exact arithmetic is a run of the named circuit. -/
theorem published_trace {row : ℕ → Col} {x : ℕ → ℕ → Col} {S : States} (N : Net row x S) (hrow : ∀ n, 3 ≤ n → RowBase (row n))
    (hbef : ∀ n, n < 3 → ¬Silent x n → RowBase (row n) ∧ Before fun v => if v = 0 then 1 else row n (T0.slot v)) {tok : ℕ → M.Tok} (go : tok 3 = ⟨M.fGO, 0⟩)
    (hf : ∀ n, 3 ≤ n → ∀ v, v < 286 → v ≠ 0 → row n (T0.slot v) = feat (tok n) v) : Trace tok (sigN x) S :=
  net_trace data_ok N hrow hbef go hf

end Chip
