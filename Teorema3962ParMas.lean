import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.RingTheory.Int.Basic
import Mathlib.Algebra.Order.Ring.Abs

/-!
Bloque 8.569 (Puente 3 unitario en N3): estructuras y motor `salto` autocontenidos de `Salto8569.lean`.
-/

namespace MILO.S8569

structure Raiz (P x y : ℤ) : Prop where
  hi : 25 ≤ P
  odd : P % 2 = 1
  norm : x ^ 2 + y ^ 2 = P ^ 2
  cop : IsCoprime x y
  pot : ∃ p m : ℕ, Nat.Prime p ∧ 1 ≤ m ∧ p % 4 = 1 ∧ P = (p : ℤ) ^ (2 * m)

lemma Raiz.ne {P x y : ℤ} (h : Raiz P x y) : P ≠ 0 := by linarith [h.hi]

lemma Raiz.c2 {P x y : ℤ} (h : Raiz P x y) : IsCoprime P 2 :=
  ⟨1, -(P / 2), by have := h.odd; omega⟩

lemma Raiz.cx {P x y : ℤ} (h : Raiz P x y) : IsCoprime P x := by
  obtain ⟨u, v, huv⟩ := h.cop
  refine ⟨v ^ 2 * P, u ^ 2 * x + 2 * u * v * y - v ^ 2 * x, ?_⟩
  linear_combination -v ^ 2 * h.norm + (u * x + v * y + 1) * huv

lemma salto {P x y T L z : ℤ} (h : Raiz P x y) (n : ℕ)
    (ht : IsCoprime P T) (e : z ^ 2 - T ^ 2 = P ^ n * L) (hl : L ≠ 0) :
    ∃ d : ℤ, d ≠ 0 ∧ d * (2 * T + P ^ n * d) = L ∧ P ^ n * |d| ≤ |L| + 2 * |T| := by
  obtain ⟨p0, m0, hpri, hpos0, _, hP0⟩ := h.pot
  have hp : Prime (p0 : ℤ) := Nat.prime_iff_prime_int.mp hpri
  have c2T : IsCoprime P (2 * T) := h.c2.mul_right ht
  have cp2T : IsCoprime (p0 : ℤ) (2 * T) := by
    obtain ⟨a, b, hab⟩ := c2T
    rw [hP0] at hab
    have hpos : 2 * m0 = (2 * m0 - 1) + 1 := by omega
    rw [hpos, pow_succ] at hab
    exact ⟨a * (p0 : ℤ) ^ (2 * m0 - 1), b, by linarith⟩
  have hprod : (P ^ n) ∣ (z - T) * (z + T) := ⟨L, by linear_combination e⟩
  have hconc : P ^ n ∣ z - T ∨ P ^ n ∣ z + T := by
    by_cases h1 : (p0 : ℤ) ∣ z - T
    · left
      have hcop : IsCoprime (P ^ n) (z + T) := by
        have hnd : ¬ ((p0 : ℤ) ∣ z + T) := by
          intro h2
          have hd2T : (p0 : ℤ) ∣ 2 * T := by
            have := dvd_sub h2 h1
            convert this using 1; ring
          obtain ⟨a, b, hab⟩ := cp2T
          have hd1 : (p0 : ℤ) ∣ 1 := by
            rw [← hab]; exact dvd_add (dvd_mul_left _ _) (dvd_mul_of_dvd_right hd2T _)
          exact hp.not_unit (isUnit_iff_dvd_one.mpr hd1)
        have hcp : IsCoprime (p0 : ℤ) (z + T) := hp.coprime_iff_not_dvd.mpr hnd
        rw [hP0, ← pow_mul]
        exact hcp.pow_left
      exact hcop.dvd_of_dvd_mul_right hprod
    · right
      have hcop : IsCoprime (P ^ n) (z - T) := by
        have hcp : IsCoprime (p0 : ℤ) (z - T) := hp.coprime_iff_not_dvd.mpr h1
        rw [hP0, ← pow_mul]
        exact hcp.pow_left
      exact hcop.dvd_of_dvd_mul_left hprod
  have hPn_pos : 0 < P ^ n := pow_pos (by linarith [h.hi]) n
  have step : ∀ w : ℤ, w ^ 2 - T ^ 2 = P ^ n * L → P ^ n ∣ w - T →
      ∃ d : ℤ, d ≠ 0 ∧ d * (2 * T + P ^ n * d) = L ∧ P ^ n * |d| ≤ |L| + 2 * |T| := by
    intro w hw ⟨d, hd⟩
    have hwd : w = T + P ^ n * d := by linarith
    have hfac : P ^ n * (d * (2 * T + P ^ n * d)) = P ^ n * L := by
      rw [hwd] at hw; linear_combination hw
    have ed : d * (2 * T + P ^ n * d) = L := mul_left_cancel₀ (ne_of_gt hPn_pos) hfac
    have nd : d ≠ 0 := by intro h0; rw [h0, zero_mul] at ed; exact hl ed.symm
    have h1 : |2 * T + P ^ n * d| ≤ |L| := by
      have habs : |L| = |d| * |2 * T + P ^ n * d| := by rw [← ed, abs_mul]
      have hd1 : 1 ≤ |d| := Int.one_le_abs nd
      nlinarith [abs_nonneg (2 * T + P ^ n * d)]
    have h2 : P ^ n * |d| = |P ^ n * d| := by
      rw [abs_mul, abs_of_pos hPn_pos]
    have h3 : |P ^ n * d| ≤ |2 * T + P ^ n * d| + |2 * T| := by
      have htri := abs_add_le (2 * T + P ^ n * d) (-(2 * T))
      have heq : (2 * T + P ^ n * d) + -(2 * T) = P ^ n * d := by ring
      rw [heq, abs_neg] at htri
      exact htri
    have h4 : |2 * T| = 2 * |T| := by rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 2)]
    exact ⟨d, nd, ed, by linarith⟩
  rcases hconc with h1 | h2
  · exact step z e h1
  · exact step (-z) (by rw [neg_sq]; exact e) (by
      obtain ⟨k, hk⟩ := h2; exact ⟨-k, by linarith⟩)

lemma extrae {a b c : ℤ} (ha : a ≠ 0) (e : b ^ 2 = a ^ 2 * c) : ∃ z : ℤ, z ^ 2 = c := by
  have hd : a ^ 2 ∣ b ^ 2 := ⟨c, e⟩
  have hna : a.natAbs ^ 2 ∣ b.natAbs ^ 2 := by
    have := Int.natAbs_dvd_natAbs.mpr hd
    simpa [Int.natAbs_pow] using this
  have hnab : a.natAbs ∣ b.natAbs := (Nat.pow_dvd_pow_iff (by decide : 2 ≠ 0)).mp hna
  have hab : a ∣ b := Int.natAbs_dvd_natAbs.mp hnab
  obtain ⟨z, hz⟩ := hab
  refine ⟨z, ?_⟩
  have hmul : a ^ 2 * z ^ 2 = a ^ 2 * c := by rw [hz] at e; linear_combination e
  exact mul_left_cancel₀ (pow_ne_zero 2 ha) hmul

structure Tramo (P K N t w x y : ℤ) : Prop where
  raiz : Raiz P x y
  ep : P = K * N
  hn : 25 ≤ N
  ht : |t| < K
  odd : K % 2 = 1
  nw : t ^ 2 + w ^ 2 = K ^ 2

theorem saltoResidual_aux {P K N x y T L z : ℤ} (h : Raiz P x y) (ep : P = K * N)
    (hn : 25 ≤ N) (ht : IsCoprime P T) (bt : |T| ≤ 9 * P ^ 2) (bl : |L| ≤ 24 * K ^ 2)
    (hl : L ≠ 0) (e : z ^ 2 = T ^ 2 + P ^ 2 * (N ^ 2 * L)) : False := by
  have n0 : N ≠ 0 := by omega
  obtain ⟨d, nd, ed, bd⟩ := salto h 2 ht
    (show z ^ 2 - T ^ 2 = P ^ 2 * (N ^ 2 * L) by linarith) (mul_ne_zero (pow_ne_zero 2 n0) hl)
  have co : IsCoprime N (2 * T) := by
    obtain ⟨a, b, r⟩ := h.c2.mul_right ht
    rw [ep] at r
    exact ⟨a * K, b, by linarith⟩
  have dd : N ^ 2 ∣ d := by
    apply (show IsCoprime (N ^ 2) (2 * T) from co.pow_left).dvd_of_dvd_mul_left
    rw [ep] at ed
    exact ⟨L - K ^ 2 * d ^ 2, by linarith⟩
  have da : N ^ 2 ∣ |d| := by
    rcases abs_choice d with f | f
    · rw [f]; exact dd
    · rw [f]; exact dvd_neg.mpr dd
  have lo := Int.le_of_dvd (abs_pos.mpr nd) da
  have up : |N ^ 2 * L| ≤ 24 * P ^ 2 := by
    rw [abs_mul, abs_of_nonneg (sq_nonneg N), ep]
    linarith only [mul_le_mul_of_nonneg_left bl (sq_nonneg N)]
  have hd : 42 < |d| := by nlinarith
  linarith only [mul_lt_mul_of_pos_left hd (sq_pos_of_ne_zero h.ne), bt, bd, up]

lemma fin {P K N t w x y U T L z : ℤ} (h : Tramo P K N t w x y) (nu : U ≠ 0)
    (ht : IsCoprime P T) (bt : |T| ≤ 9 * (K * N) ^ 2) (bl : |L| ≤ 24 * K ^ 2)
    (hl : L ≠ 0) (e : z ^ 2 = (U * w) ^ 2 * (T ^ 2 + (K * N) ^ 2 * (N ^ 2 * L))) : False := by
  have hw : w ≠ 0 := by
    intro ew
    have nw := h.nw
    rw [ew] at nw
    nlinarith [h.ht, abs_nonneg t, sq_abs t]
  obtain ⟨a, ea⟩ := extrae (mul_ne_zero nu hw) e
  rw [← h.ep] at ea bt
  exact saltoResidual_aux h.raiz h.ep h.hn ht bt bl hl ea

lemma ajuste {P T b c : ℤ} (h : IsCoprime P b) (e : T = b + P * c) : IsCoprime P T := by
  obtain ⟨u, v, f⟩ := h
  exact ⟨u - v * c, v, by rw [e]; linarith⟩

lemma limites {P K N t w x y : ℤ} (h : Tramo P K N t w x y) :
    x ^ 2 ≤ (K * N) ^ 2 ∧ -(K * N) ^ 2 ≤ t * K * N ^ 2 ∧ t * K * N ^ 2 ≤ (K * N) ^ 2 ∧
    (t - K) ≠ 0 ∧ (t + K) ≠ 0 ∧ (2 * t - K) ≠ 0 ∧ (2 * t + K) ≠ 0 ∧
    |(t - K) * (t + K)| ≤ 24 * K ^ 2 ∧ |(2 * t - K) * (2 * t + K)| ≤ 24 * K ^ 2 ∧
    |(-4) * (t - K) * (2 * t - K)| ≤ 24 * K ^ 2 := by
  have n := h.raiz.norm
  rw [h.ep] at n
  obtain ⟨a, b⟩ := abs_lt.mp h.ht
  have o := h.odd
  have k : 0 ≤ K * N ^ 2 := mul_nonneg (by omega) (sq_nonneg _)
  refine ⟨by linarith [sq_nonneg y], by linarith [mul_le_mul_of_nonneg_right a.le k],
    by linarith [mul_le_mul_of_nonneg_right b.le k], by omega, by omega, by omega, by omega, ?_, ?_, ?_⟩
  all_goals apply abs_le.mpr; constructor <;>
    linarith only [sq_nonneg t, sq_nonneg (K - t), sq_nonneg (K + t), sq_nonneg w, h.nw]

/-- Teorema #3962 (`ParMas`, `FORMAL_N3/Salto8569.lean`, L134--L147):
Exclusión directa de la forma `(2X, 3X + Y)` en el tramo parcial unitario mediante salto
residual (`#3958`). -/
theorem ParMas {P K N t w x y U V : ℤ} (h : Tramo P K N t w x y) (nu : U ≠ 0)
    (e : K * ((2 * (V * x)) ^ 2 + (3 * (V * x) + U * y) ^ 2) -
      2 * t * (2 * (V * x)) * (3 * (V * x) + U * y) =
      K * N ^ 2 * w ^ 2 * (U ^ 2 + V ^ 2)) : False := by
  obtain ⟨hx, ht, ht', a, _, c, _, _, _, lc⟩ := limites h
  have nx := h.raiz.norm
  rw [h.ep] at nx
  have co : IsCoprime P (2 * x ^ 2) := IsCoprime.mul_right h.raiz.c2 h.raiz.cx.pow_right
  refine fin (T := 2 * x ^ 2 + 2 * (K * N) ^ 2 - 3 * t * K * N ^ 2)
    (z := 1 * ((-K * N ^ 2 * w ^ 2 + 13 * K * x ^ 2 - 12 * t * x ^ 2) * V + (-x * y * (-3 * K + 2 * t)) * U))
    h nu (ajuste (c := 2 * P - 3 * t * N) co (by rw [h.ep]; ring)) ?_ lc
    (mul_ne_zero (mul_ne_zero (by decide) a) c) ?_
  · apply abs_le.mpr
    constructor <;> linarith only [hx, ht, ht', sq_nonneg x, sq_nonneg (K * N)]
  · linear_combination 1 ^ 2 * (-K * N ^ 2 * w ^ 2 + 13 * K * x ^ 2 - 12 * t * x ^ 2) * e +
      U ^ 2 * (K ^ 2 * N ^ 2 * w ^ 2 - 4 * K ^ 2 * x ^ 2 + 4 * t ^ 2 * x ^ 2) * nx +
      U ^ 2 * (-K ^ 2 * N ^ 4 * w ^ 2 + 4 * K ^ 2 * N ^ 2 * x ^ 2 - 4 * x ^ 4) * h.nw

end MILO.S8569
