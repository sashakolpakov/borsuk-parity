module

public import BorsukParity.TrialData

@[expose] public section

namespace BorsukParity.TrialData

/-- Inputs for illumination. The integer success is a lower bound
on the probability for a pair of directions, in units of 10⁻⁵⁰. -/
structure LightRow where
  d : ℕ
  radius : ℕ
  success : ℕ
  trials : ℕ
  lights : ℕ
deriving DecidableEq

def LightRow.fail (a : LightRow) : ℕ := failNum a.success

def LightRow.valid (a : LightRow) : Prop :=
  0 < a.radius ∧ (10^8 + 4*a.radius)^2 < 2*10^16 ∧ a.success ≤ 10^50 ∧
  0 < a.trials ∧ 2*a.trials ≤ a.lights ∧
  (2*a.radius + 10^8)^a.d * powerUp a.fail 64 a.trials <
    (a.lights - 2*a.trials + 1) * ((2*a.radius)^a.d * scale)

instance (a : LightRow) : Decidable a.valid := by unfold LightRow.valid; infer_instance

def lightRows : List LightRow := [
  ⟨14, 2149562, 2908987483061088826459509344932848183618105859223, 1369, 2806⟩,
  ⟨15, 1960054, 2382140565446045286783518581718634787840531663265, 1856, 3794⟩,
  ⟨16, 1797864, 1952104086827681900035430681456210584530207416708, 2493, 5087⟩,
  ⟨17, 1657707, 1600685943501112353860953323683530280644330981711, 3325, 6773⟩,
  ⟨18, 1535559, 1313231890755831570524868794302025223477702534829, 4404, 8959⟩,
  ⟨19, 1428306, 1077903838139368738871265449416767269159386506725, 5801, 11787⟩,
  ⟨20, 1333499, 885106630731614237558509897512710744573724553714, 7603, 15431⟩,
  ⟨21, 1249189, 727051148782674994377896828981098375136428596200, 9920, 20113⟩,
  ⟨22, 1173802, 597408318151895712973944546938851689894271631171, 12890, 26114⟩,
  ⟨23, 1106060, 491018544472672908166513735856517099190778704458, 16690, 33786⟩,
  ⟨24, 1044910, 403673290988675756524621444910336874895441751878, 21540, 43574⟩]

theorem lights_valid : ∀ a ∈ lightRows, LightRow.valid a := by
  decide +kernel

end BorsukParity.TrialData
