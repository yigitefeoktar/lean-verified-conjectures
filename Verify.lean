import MathsFactory

/-!
Run `lake env lean Verify.lean` after `lake build`.

Each line restates one OEIS claim exactly as it is defined in the matching `Statement.lean`,
and Lean accepts the proof. `#print axioms` should list only `propext`, `Classical.choice` and
`Quot.sound`, the standard axioms of Lean and Mathlib. It must not list `sorryAx`, which would
mean an unfinished proof.
-/

theorem A394343_proved : MathsFactory.OeisA394343.Claim := MathsFactory.OeisA394343.proof
theorem A375485_proved : MathsFactory.OeisA375485.Claim := MathsFactory.OeisA375485.proof
theorem A377464_proved : MathsFactory.OeisA377464.Claim := MathsFactory.OeisA377464.proof
theorem A383776_proved : MathsFactory.OeisA383776.Claim := MathsFactory.OeisA383776.proof
theorem A387911_proved : MathsFactory.OeisA387911.Claim := MathsFactory.OeisA387911.proof
/-- A second, independently written proof of the A387911 claim. -/
theorem A387911_proved_again : MathsFactory.OeisA387911.Claim :=
  MathsFactory.OeisA387911.claude_claim
theorem A395426_proved : MathsFactory.OeisA395426.Claim := MathsFactory.OeisA395426.proof
theorem A241807_proved : MathsFactory.OeisA241807.Claim := MathsFactory.OeisA241807.proof
theorem A328881_proved : MathsFactory.OeisA328881.Claim := MathsFactory.OeisA328881.proof
theorem A372313_proved : MathsFactory.OeisA372313.Claim := MathsFactory.OeisA372313.proof
/-- A disproof: the conjecture printed in A384162 is false. -/
theorem A384162_disproved : ¬ MathsFactory.OeisA384162.Claim := MathsFactory.OeisA384162.proof
theorem A391598_proved : MathsFactory.OeisA391598.Claim := MathsFactory.OeisA391598.proof
theorem A392210_proved : MathsFactory.OeisA392210.Claim := MathsFactory.OeisA392210.proof
theorem A386623_proved : MathsFactory.OeisA386623.Claim := MathsFactory.OeisA386623.proof
theorem A398180_disproved : ¬ MathsFactory.OeisA398180.Claim := MathsFactory.OeisA398180.proof
theorem A391636_proved : MathsFactory.OeisA391636.Claim := MathsFactory.OeisA391636.proof
theorem A377278_proved : MathsFactory.OeisA377278.Claim := MathsFactory.OeisA377278.proof
theorem A378145_proved : MathsFactory.OeisA378145.Claim := MathsFactory.OeisA378145.proof
theorem A378277_proved : MathsFactory.OeisA378277.Claim := MathsFactory.OeisA378277.proof
theorem A386776_proved : MathsFactory.OeisA386776.Claim := MathsFactory.OeisA386776.proof
theorem A395419_proved : MathsFactory.OeisA395419.Claim := MathsFactory.OeisA395419.proof
theorem A401105_disproved : ¬ MathsFactory.OeisA401105.Claim := MathsFactory.OeisA401105.proof
theorem A384233_proved : MathsFactory.OeisA384233.Claim := MathsFactory.OeisA384233.proof
theorem A387914_proved : MathsFactory.OeisA387914.Claim := MathsFactory.OeisA387914.proof
theorem A392001_disproved : ¬ MathsFactory.OeisA392001.Claim := MathsFactory.OeisA392001.proof
theorem A376082_proved : MathsFactory.OeisA376082.Claim := MathsFactory.OeisA376082.proof
theorem A401709_proved : MathsFactory.OeisA401709.Claim := MathsFactory.OeisA401709.proof
theorem A401850_proved : MathsFactory.OeisA401850.Claim := MathsFactory.OeisA401850.proof
theorem A380912_proved : MathsFactory.OeisA380912.Claim := MathsFactory.OeisA380912.proof
theorem A230032_disproved : ¬ MathsFactory.OeisA230032.Claim := MathsFactory.OeisA230032.proof
theorem A401680_proved : MathsFactory.OeisA401680.Claim := MathsFactory.OeisA401680.proof
theorem A340317_proved : MathsFactory.OeisA340317.Claim := MathsFactory.OeisA340317.proof
theorem A384488_proved : MathsFactory.OeisA384488.Claim := MathsFactory.OeisA384488.proof
theorem A316312_proved : MathsFactory.OeisA316312.Claim := MathsFactory.OeisA316312.proof
theorem A385008_disproved : ¬ MathsFactory.OeisA385008.Claim := MathsFactory.OeisA385008.proof
theorem A386245_disproved : ¬ MathsFactory.OeisA386245.Claim := MathsFactory.OeisA386245.proof
theorem A225065_proved : MathsFactory.OeisA225065.Claim := MathsFactory.OeisA225065.proof
theorem A062400_proved : MathsFactory.OeisA062400.Claim := MathsFactory.OeisA062400.proof
theorem A070797_proved : MathsFactory.OeisA070797.Claim := MathsFactory.OeisA070797.proof
theorem A145265_proved : MathsFactory.OeisA145265.Claim := MathsFactory.OeisA145265.proof
theorem A236532_proved : MathsFactory.OeisA236532.Claim := MathsFactory.OeisA236532.proof
theorem A303548_proved : MathsFactory.OeisA303548.Claim := MathsFactory.OeisA303548.proof
theorem A328567_proved : MathsFactory.OeisA328567.Claim := MathsFactory.OeisA328567.proof
theorem A329885_proved : MathsFactory.OeisA329885.Claim := MathsFactory.OeisA329885.proof
theorem A332011_proved : MathsFactory.OeisA332011.Claim := MathsFactory.OeisA332011.proof
theorem A337385_disproved : ¬ MathsFactory.OeisA337385.Claim := MathsFactory.OeisA337385.proof
theorem A341691_proved : MathsFactory.OeisA341691.Claim := MathsFactory.OeisA341691.proof
theorem A343752_proved : MathsFactory.OeisA343752.Claim := MathsFactory.OeisA343752.proof
theorem A365661_proved : MathsFactory.OeisA365661.Claim := MathsFactory.OeisA365661.proof
theorem A365849_proved : MathsFactory.OeisA365849.Claim := MathsFactory.OeisA365849.proof
theorem A372438_proved : MathsFactory.OeisA372438.Claim := MathsFactory.OeisA372438.proof
theorem A372966_proved : MathsFactory.OeisA372966.Claim := MathsFactory.OeisA372966.proof
theorem A374318_proved : MathsFactory.OeisA374318.Claim := MathsFactory.OeisA374318.proof
theorem A381079_proved : MathsFactory.OeisA381079.Claim := MathsFactory.OeisA381079.proof
theorem A381699_proved : MathsFactory.OeisA381699.Claim := MathsFactory.OeisA381699.proof
theorem A384337_proved : MathsFactory.OeisA384337.Claim := MathsFactory.OeisA384337.proof
theorem A394710_proved : MathsFactory.OeisA394710.Claim := MathsFactory.OeisA394710.proof

#print axioms A394343_proved
#print axioms A375485_proved
#print axioms A377464_proved
#print axioms A383776_proved
#print axioms A387911_proved
#print axioms A387911_proved_again
#print axioms A395426_proved
#print axioms A241807_proved
#print axioms A328881_proved
#print axioms A372313_proved
#print axioms A384162_disproved
#print axioms A391598_proved
#print axioms A392210_proved
#print axioms A386623_proved
#print axioms A398180_disproved
#print axioms A391636_proved
#print axioms A377278_proved
#print axioms A378145_proved
#print axioms A378277_proved
#print axioms A386776_proved
#print axioms A395419_proved
#print axioms A401105_disproved
#print axioms A384233_proved
#print axioms A387914_proved
#print axioms A392001_disproved
#print axioms A376082_proved
#print axioms A401709_proved
#print axioms A401850_proved
#print axioms A380912_proved
#print axioms A230032_disproved
#print axioms A401680_proved
#print axioms A340317_proved
#print axioms A384488_proved
#print axioms A316312_proved
#print axioms A385008_disproved
#print axioms A386245_disproved
#print axioms A225065_proved
#print axioms A062400_proved
#print axioms A070797_proved
#print axioms A145265_proved
#print axioms A236532_proved
#print axioms A303548_proved
#print axioms A328567_proved
#print axioms A329885_proved
#print axioms A332011_proved
#print axioms A337385_disproved
#print axioms A341691_proved
#print axioms A343752_proved
#print axioms A365661_proved
#print axioms A365849_proved
#print axioms A372438_proved
#print axioms A372966_proved
#print axioms A374318_proved
#print axioms A381079_proved
#print axioms A381699_proved
#print axioms A384337_proved
#print axioms A394710_proved
