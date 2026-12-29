/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjShiftedSectionPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjShiftedSectionScalar
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensorComparison

/-!
# Shifted global sections pulled back along a morphism into `Proj`, and their linearity

Let `S = ⨁_{d ≥ 0} 𝒮 d` be a nonnegatively graded ring, `M = ⨁_{i ∈ ℤ} 𝒨 i` a graded
`S`-module, and `h : Y ⟶ Proj 𝒮` a morphism of schemes. A homogeneous element `m` of degree `n`
names a global section `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeNToGlobalSections` of
`M(n)~` on `Proj 𝒮`, and the unit of the adjunction `h^* ⊣ h_*` carries it to a global section
of `h^*(M(n)~)` on `Y`. This file forms that composite and proves it linear over the ring of
functions on an **affine** scheme `Z` equipped with a ring map `c : Γ(Z, 𝒪_Z) ⟶ 𝒮_0`, the
scalars acting on the target through

`f = h ≫ (Proj 𝒮 ⟶ Spec 𝒮_0 ⟶ Spec Γ(Z, 𝒪_Z) ≅ Z)`.

That linearity is what `DCAG.AlgebraicGeometry.AffineHomRecovery.homEquiv` asks for in order to
recover a morphism `f^*ℳ_n ⟶ h^*(M(n)~)` of `𝒪_Y`-modules from its effect on global sections;
additivity is not enough.

## The four steps of the linearity

The scalar travels along four identifications, and three of them were already in the tree:

1. the `Γ(Z, 𝒪_Z)`-action on homogeneous sections is the degree-zero action of the graded ring of
   sections (`DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.strHom_smul_of`);
2. a degree-zero scalar acts on shifted global sections by multiplication by the function
   `π^♯(a)`, `π : Proj 𝒮 ⟶ Spec 𝒮_0` the structure morphism
   (`DCAG.AlgebraicGeometry.ProjShiftedSections.degreeNToGlobalSections_smul`);
3. the pullback unit is semilinear along `h^♯`
   (`DCAG.RingedSpace.pullbackUnit_smul`);
4. `h^♯(π^♯(c r)) = f^♯ r`, which is `appTop_structureComposite` below.

Step 4 is pure `Scheme.Hom.appTop` bookkeeping: `appTop` is contravariantly functorial, the
`appTop` of `Z.isoSpec.inv` is the inverse of the `Γ`-`Spec` unit at `Γ(Z, 𝒪_Z)`
(`isoSpec_inv_appTop`), and `Scheme.ΓSpecIso_inv_naturality` moves `c` across `Spec.map c`. No
geometry enters; the geometric content of the composite — that `f` is the morphism a triple
recovers from its degree-zero part — is
`DCAG.AlgebraicGeometry.ProjTripleStructureMorphism.toProj_comp_toSpecZero_over_affine`, and
nothing of it is needed here.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjShiftedSections.degreeZeroPullbackHom`: the ring map
  `𝒮_0 ⟶ Γ(Proj 𝒮, 𝒪)` of the structure morphism, bundled.

## Implementation notes

`pullbackDegreeN` lands in the sections over `h^{-1}⊤` rather than over `⊤`: that is the open at
which `DCAG.RingedSpace.pullbackUnit` produces its value, and it is `⊤` definitionally, so no
transport along an equality of opens appears anywhere below. It is also the open at which
`DCAG.AlgebraicGeometry.AffineHomRecovery.pushforward_sectionsTop_eq` reads the sections of
`f_*h^*(M(n)~)` over `⊤`, which is why the composite can be handed to `homEquiv` directly.

`structureCompositeSharp` is a named `def` with a declared type, not a type ascription on
`f.appTop r`: the scalar type `Γ(Y, h^{-1}⊤)` has to be presented as
`(structureRingSheaf Y).obj.obj (h^{-1}⊤)` for the `HSMul` instance of the sections of a sheaf of
modules to be found, and `inferType` on an ascribed term keeps the term's own type. This is the
cure recorded for `pullbackDegreeZero` in
`SchemeTheory.ConstructionsOfSchemes.Constructions.ProjShiftedSectionScalar`.

## References

* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
* [Stacks Project, Tag 01O6](https://stacks.math.columbia.edu/tag/01O6)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace DirectSum
open AlgebraicGeometry.ProjectiveSpectrum.Proj (associatedModuleSheaf)
open DCAG.GradedModule (shiftedGrading)
open RingedSpaceModuleAdjunction (opensMap)
open scoped DCAG.GradedLocalization

universe u w t

namespace DCAG.AlgebraicGeometry.ProjShiftedSections

variable {S : Type u} {σ : Type w} [CommRing S] [SetLike σ S] [AddSubgroupClass σ S]
  (𝒮 : ℕ → σ) [GradedRing 𝒮]

/-- **The ring map `𝒮_0 ⟶ Γ(Proj 𝒮, 𝒪)` of the structure morphism**, bundled as a morphism of
`CommRingCat`: the inverse of the `Γ`-`Spec` unit at `𝒮_0` followed by the global sections of
`π : Proj 𝒮 ⟶ Spec 𝒮_0`. Its value on a degree-zero element is the function
`DCAG.AlgebraicGeometry.ProjShiftedSections.pullbackDegreeZero`, whose value at every point of
`Proj 𝒮` is the fraction `a / 1`. -/
def degreeZeroPullbackHom :
    CommRingCat.of (𝒮 0) ⟶ Γ(AlgebraicGeometry.Proj 𝒮, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of (𝒮 0))).inv ≫ (AlgebraicGeometry.Proj.toSpecZero 𝒮).appTop

end DCAG.AlgebraicGeometry.ProjShiftedSections

end
