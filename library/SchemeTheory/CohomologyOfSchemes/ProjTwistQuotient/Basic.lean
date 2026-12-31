/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistQuotient/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.InvertibleRankOne
public import SchemeTheory.CohomologyOfSchemes.ProjTwistPowers.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistFlatness.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Absolute
public import SchemeTheory.LimitsOfSchemes.FiniteAffineCover
public import SchemeTheory.MorphismsOfSchemes.AmplePullback.Restriction
public import SchemeTheory.PropertiesOfSchemes.AmpleLocalGeneration.FromExtension
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Coherent modules as quotients of twisting sheaves

Let `𝒜` be an `ℕ`-graded ring generated in degree one over `𝒜 0`.

## Main results

* `AlgebraicGeometry.ProjTwistQuotient.exists_epi_coproduct_twistingSheaf_of_isCoherent`: if `𝒪(1)`
  is ample on `Proj 𝒜`, every coherent module is a quotient of a finite direct sum of twisting
  sheaves.

## References

* [Stacks Project, Tag 0B5Q](https://stacks.math.columbia.edu/tag/0B5Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry AlgebraicGeometry.ProjectiveSpectrum.Proj

universe u w

namespace DCAG.AlgebraicGeometry.ProjTwistQuotient

attribute [local instance_reducible] AlgebraicGeometry.Scheme.Modules

variable {S : Type u} [CommRing S] {σ : Type w} [SetLike σ S] [AddSubgroupClass σ S]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- **Stacks 0B5Q.** Let `𝒜` be generated in degree one over `𝒜 0` and `𝒪(1)` ample on `Proj 𝒜`.
Every coherent module on `Proj 𝒜` is a quotient of a finite direct sum of twisting sheaves `𝒪(d)`.
-/
theorem exists_epi_coproduct_twistingSheaf_of_isCoherent
    (hgen : Algebra.adjoin (𝒜 0) ((𝒜 1 : Set S)) = ⊤)
    (hL : have := TwistMapsInvertible.isInvertibleModule_twistingSheaf_of_adjoin 𝒜 hgen 1
      DCAG.Ample.IsAmple (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 1))
    (F : (AlgebraicGeometry.Proj 𝒜).Modules) [_root_.SheafOfModules.IsCoherent F] :
    ∃ (r : ℕ) (d : Fin r → ℤ),
      ∃ φ : (∐ fun j : Fin r => twistingSheaf 𝒜 (d j)) ⟶ F, Epi φ := by
  have := TwistMapsInvertible.isInvertibleModule_twistingSheaf_of_adjoin 𝒜 hgen 1
  obtain ⟨T, r, d, b, hb, e, hse, hX₃, _, _⟩ :=
    DCAG.AmpleLocalGeneration.isQuotientOfNegativeTwists_of_isAmple _ hL 0 F
      (_root_.SheafOfModules.isQuasicoherent_of_isCoherent F)
      _root_.SheafOfModules.IsCoherent.isFiniteType
  subst hX₃
  let a : (∐ fun j : Fin r => twistingSheaf 𝒜 (-(d j))) ≅ T.X₂ :=
    Sigma.mapIso (fun j =>
        (ProjTwistPowers.tensorPowModuleIsoTwistingSheaf 𝒜 hgen (-(d j))).symm) ≪≫
      (hb.isColimit.coconePointUniqueUpToIso (colimit.isColimit _)).symm ≪≫ e.symm
  have ha : IsIso a.hom := a.isIso_hom
  exact ⟨r, fun j => -(d j), a.hom ≫ T.g, epi_comp' (IsIso.epi_of_iso a.hom) hse.epi_g⟩

/-- Every twisting sheaf on `Proj 𝒜` is invertible if `𝒜` is generated in degree one over `𝒜 0`. -/
@[ega "II 2.6.1", ega "II 3.2.5" "special case"]
theorem isInvertibleModule_twistingSheaf_of_adjoin_degree_one
    (hgen : Algebra.adjoin (𝒜 0) (Set.range fun f : 𝒜 1 => (f : S)) = ⊤) (n : ℤ) :
    DCAG.Ample.IsInvertibleModule (AlgebraicGeometry.Proj 𝒜) (twistingSheaf 𝒜 n) :=
  DCAG.AlgebraicGeometry.TwistFlatness.isInvertible_twistingSheaf_of_adjoin_degree_one 𝒜 hgen n

end DCAG.AlgebraicGeometry.ProjTwistQuotient

end
