/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Flat/FaithfullyFlat/CountablyGeneratedProjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Descent
public import Preliminaries.CommutativeAlgebra.MittagLeffler.ProjectiveCharacterization

/-!
# Faithfully flat descent of countably generated projective modules

## Main results

* `Module.countablyGenerated_and_projective_of_faithfullyFlat_baseChange`: for `R → S` faithfully
  flat, `M` is countably generated and projective if `S ⊗[R] M` is.

## References

* [Stacks Project, Tag 05A6](https://stacks.math.columbia.edu/tag/05A6)
-/

@[expose] public section

universe uR uS uM uT

open scoped TensorProduct

namespace DCAG.Projective.CountablyGeneratedDescent

/-- Countable generation passes to a universe lift: a countable generating set is the image of one
under the surjection `M → ULift M`. -/
private theorem countablyGenerated_ulift {R : Type*} [Semiring R] {M : Type*} [AddCommMonoid M]
    [Module R M] (hM : Module.CountablyGenerated R M) :
    Module.CountablyGenerated R (ULift.{uT} M) := by
  obtain ⟨I, hI, f, hf⟩ := (Module.CountablyGenerated.iff_exists_surjective R M).mp hM
  exact (Module.CountablyGenerated.iff_exists_surjective R _).mpr
    ⟨I, hI, ULift.moduleEquiv.symm.toLinearMap ∘ₗ f, ULift.moduleEquiv.symm.surjective.comp hf⟩

/-- For isomorphisms `A ≃ₐ[R] B` and `M ≃ₗ[R] N`, if `A ⊗[R] M` is projective over `A`, then
`B ⊗[R] N` is projective over `B`. -/
private theorem projective_tensorProduct_of_equiv {R : Type*} [CommRing R] {A : Type*} [CommRing A]
    [Algebra R A] {B : Type*} [CommRing B] [Algebra R B] {M N : Type*} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] (e : A ≃ₐ[R] B) (f : M ≃ₗ[R] N)
    [Module.Projective A (A ⊗[R] M)] : Module.Projective B (B ⊗[R] N) := by
  have := RingHomInvPair.of_ringEquiv e.toRingEquiv
  have := RingHomInvPair.of_ringEquiv e.toRingEquiv.symm
  have key : ∀ (a : A) (x : A ⊗[R] M), TensorProduct.congr e.toLinearEquiv f (a • x) =
      e a • TensorProduct.congr e.toLinearEquiv f x := by
    intro a x
    induction x using TensorProduct.inductionOn with
    | tmul a' m => simp [TensorProduct.smul_tmul']
    | add x y hx hy => rw [smul_add, map_add, map_add, hx, hy, smul_add]
  exact Module.Projective.of_equiv (σ := (e.toRingEquiv : A →+* B))
    { TensorProduct.congr e.toLinearEquiv f with map_smul' := key }

/-- Let `S` be faithfully flat over `R` and let `M` be a countably generated `R`-module. If
`S ⊗[R] M` is projective over `S`, then `M` is projective. Here `R` is small in the common universe
of `S` and `M`. See also [SGA, 3 VIB 11.8.1], [SGA, 3 VIB 11.8.2], [SGA, 3 VIB 11.9.1]. -/
private theorem projective_of_countablyGenerated_of_projective_tensorProduct_of_small {R : Type uR}
    [CommRing R] [Small.{uS} R] {S : Type uS} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    {M : Type uS} [AddCommGroup M] [Module R M]
    (hP : Module.Projective S (S ⊗[R] M)) (hM : Module.CountablyGenerated R M) :
    Module.Projective R M := by
  obtain ⟨hflat, hML, -⟩ :=
    (Module.projective_iff_flat_and_mittagLeffler_and_exists_sSupIndep_countable_span S
      (S ⊗[R] M)).mp hP
  refine (Module.projective_iff_flat_and_mittagLeffler_and_exists_sSupIndep_countable_span R M).mpr
    ⟨Module.Flat.of_flat_tensorProduct R M S,
      Module.mittagLeffler_of_mittagLeffler_tensorProduct hML, {⊤},
      sSupIndep_singleton _, sSup_singleton, ?_⟩
  rintro N rfl
  exact hM

/-- Stacks 05A6, second conjunct, with the ring, the algebra and the module in unrelated universes:
replace `S` and `M` by their lifts to `max uR uS uM`, where the previous lemma applies, and bring
the conclusion back down. See also [SGA, 3 VIB 11.8.1], [SGA, 3 VIB 11.8.2], [SGA, 3 VIB 11.9.1]. -/
private theorem projective_of_countablyGenerated_of_projective_tensorProduct (R : Type uR)
    [CommRing R] (S : Type uS) [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S]
    (M : Type uM) [AddCommGroup M] [Module R M] [Module.Projective S (S ⊗[R] M)]
    (hM : Module.CountablyGenerated R M) : Module.Projective R M := by
  have hFF : Module.FaithfullyFlat R (ULift.{max uR uS uM} S) :=
    Module.FaithfullyFlat.of_linearEquiv R S ULift.moduleEquiv
  have hP : Module.Projective (ULift.{max uR uS uM} S)
      (ULift.{max uR uS uM} S ⊗[R] ULift.{max uR uS uM} M) :=
    projective_tensorProduct_of_equiv ULift.algEquiv.symm ULift.moduleEquiv.symm
  have : Module.Projective R (ULift.{max uR uS uM} M) :=
    projective_of_countablyGenerated_of_projective_tensorProduct_of_small hP
      (countablyGenerated_ulift hM)
  exact Module.Projective.of_ulift

/-- Let `R → S` be a faithfully flat ring map and let `M` be an `R`-module. If the `S`-module
`S ⊗_R M` is countably generated and projective, then `M` is countably generated and projective.
See also [SGA, 3 VIB 11.8.2], [SGA, 3 VIB 11.8.1]. -/
@[stacks 05A6]
theorem _root_.Module.countablyGenerated_and_projective_of_faithfullyFlat_baseChange
    {R : Type*}
    [CommRing R] {S : Type*} [CommRing S] [Algebra R S] [Module.FaithfullyFlat R S] {M : Type*}
    [AddCommGroup M] [Module R M] [Module.Projective S (S ⊗[R] M)]
    (hM : Module.CountablyGenerated S (S ⊗[R] M)) :
    Module.CountablyGenerated R M ∧ Module.Projective R M :=
  have hCG : Module.CountablyGenerated R M :=
    countablyGenerated_of_faithfullyFlat_baseChange R S M hM
  ⟨hCG, projective_of_countablyGenerated_of_projective_tensorProduct R S M hCG⟩

end DCAG.Projective.CountablyGeneratedDescent
