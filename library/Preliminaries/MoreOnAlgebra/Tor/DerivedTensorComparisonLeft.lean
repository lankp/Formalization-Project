/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Tor/DerivedTensorComparisonLeft.lean
StacksFrontier/Homology/Tor/KFlatResolutionSingleTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; corrected; reduced to the
declarations that this library needs; names of modules. It was changed by Pat Lank in 2026.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionBySumsOfExtensionsByZero
public import Preliminaries.MoreOnAlgebra.KFlat.AcyclicModule
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSided
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor
public import Preliminaries.MoreOnAlgebra.Tor.ModuleKFlatResolutions

/-!
# The derived tensor product with a K-flat complex, for one pair

For a commutative ring `R`, a derived tensor product `K ⊗ᴸ_R L` is `K ⊗_R L` as soon as one of the
two complexes is K-flat. The comparison of `CochainComplex.DerivedTensor.DerivedTensorProduct` asks
for both; a K-flat resolution of the other one reduces to it.

## Main results

* `CochainComplex.DerivedTensor.OneSided.nonempty_comparisonLeft_of_kFlat`: the case of a K-flat
  left factor.

## References

* [Stacks Project, Tag 06Y4](https://stacks.math.columbia.edu/tag/06Y4)
* [Stacks Project, Tag 064M](https://stacks.math.columbia.edu/tag/064M)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace CochainComplex.DerivedTensor

/-- Tensoring with a K-flat complex on the left preserves quasi-isomorphisms. -/
theorem quasiIso_tleftCochain_map_of_kFlat {R : Type u} [CommRing R]
    (P : CochainComplex (ModuleCat.{u} R) ℤ)
    (hP : CochainComplex.KFlat.{u, u} P) {X Y : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : X ⟶ Y) (hf : QuasiIso f) :
    QuasiIso ((CochainComplex.tleftCochain P).map f) :=
  CochainComplex.KFlatBifunctor.quasiIso_of_kFlatLeft (curriedTensor (ModuleCat.{u} R)) P
    (CochainComplex.KFlat.kFlatLeft_of_kFlat.{u, u} hP) f hf

namespace OneSided

attribute [local instance] HasDerivedCategory.standard

variable {R : Type u} [CommRing R]

/-- If `K` is K-flat, then a derived tensor product `K ⊗ᴸ_R L` is isomorphic to `K ⊗_R L`. -/
theorem nonempty_comparisonLeft_of_kFlat (T : DerivedTensorProduct R)
    (K L : CochainComplex (ModuleCat.{u} R) ℤ) (hK : CochainComplex.KFlat.{u, u} K) :
    Nonempty ((T.tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (K ⊗ L)) := by
  obtain ⟨P, p, hP, -, hp, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} L
  have h₁ : IsIso (DerivedCategory.Q.map p) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ p).2 hp
  have h₂ : IsIso (DerivedCategory.Q.map ((CochainComplex.tleftCochain K).map p)) :=
    (DerivedCategory.isIso_Q_map_iff_quasiIso _ _).2 (quasiIso_tleftCochain_map_of_kFlat K hK p hp)
  exact ⟨((T.tensor.obj (DerivedCategory.Q.obj K)).mapIso
      (@asIso _ _ _ _ (DerivedCategory.Q.map p) h₁)).symm ≪≫
    T.comparison K P hK hP ≪≫
    @asIso _ _ _ _ (DerivedCategory.Q.map ((CochainComplex.tleftCochain K).map p)) h₂⟩

end OneSided

end CochainComplex.DerivedTensor
