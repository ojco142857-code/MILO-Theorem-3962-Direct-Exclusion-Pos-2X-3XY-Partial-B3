import Teorema3962ParMas

namespace MILO.S8569

theorem motor1_identidad_ParMas (K N t w x y U V : ℤ)
    (nx : x ^ 2 + y ^ 2 = (K * N) ^ 2) (nw : t ^ 2 + w ^ 2 = K ^ 2)
    (e : K * ((2 * (V * x)) ^ 2 + (3 * (V * x) + U * y) ^ 2) -
      2 * t * (2 * (V * x)) * (3 * (V * x) + U * y) =
      K * N ^ 2 * w ^ 2 * (U ^ 2 + V ^ 2)) :
    (1 * ((-K * N ^ 2 * w ^ 2 + 13 * K * x ^ 2 - 12 * t * x ^ 2) * V + (-x * y * (-3 * K + 2 * t)) * U)) ^ 2 =
      (U * w) ^ 2 * ((2 * x ^ 2 + 2 * (K * N) ^ 2 - 3 * t * K * N ^ 2) ^ 2 +
        (K * N) ^ 2 * (N ^ 2 * ((-4) * (t - K) * (2 * t - K)))) := by
  linear_combination 1 ^ 2 * (-K * N ^ 2 * w ^ 2 + 13 * K * x ^ 2 - 12 * t * x ^ 2) * e +
    U ^ 2 * (K ^ 2 * N ^ 2 * w ^ 2 - 4 * K ^ 2 * x ^ 2 + 4 * t ^ 2 * x ^ 2) * nx +
    U ^ 2 * (-K ^ 2 * N ^ 4 * w ^ 2 + 4 * K ^ 2 * N ^ 2 * x ^ 2 - 4 * x ^ 4) * nw

theorem motor2_cota_T_ParMas {K N t x : ℤ} (hx : x ^ 2 ≤ (K * N) ^ 2)
    (h1 : -(K * N) ^ 2 ≤ t * K * N ^ 2) (h2 : t * K * N ^ 2 ≤ (K * N) ^ 2) :
    |2 * x ^ 2 + 2 * (K * N) ^ 2 - 3 * t * K * N ^ 2| ≤ 9 * (K * N) ^ 2 := by
  apply abs_le.mpr; constructor <;> linarith [sq_nonneg x, sq_nonneg (K * N)]

theorem motor3_no_anulacion_L {K t : ℤ} (ht : |t| < K) (odd : K % 2 = 1) :
    (-4) * (t - K) * (2 * t - K) ≠ 0 := by
  have ⟨a, b⟩ := abs_lt.mp ht
  exact mul_ne_zero (mul_ne_zero (by decide) (by omega)) (by omega)

theorem teorema_maestro_3962 {P K N t w x y U V : ℤ} (h : Tramo P K N t w x y) (nu : U ≠ 0)
    (e : K * ((2 * (V * x)) ^ 2 + (3 * (V * x) + U * y) ^ 2) -
      2 * t * (2 * (V * x)) * (3 * (V * x) + U * y) =
      K * N ^ 2 * w ^ 2 * (U ^ 2 + V ^ 2)) : False :=
  ParMas h nu e

#print axioms ParMas
#print axioms motor1_identidad_ParMas
#print axioms motor2_cota_T_ParMas
#print axioms motor3_no_anulacion_L
#print axioms teorema_maestro_3962

end MILO.S8569
