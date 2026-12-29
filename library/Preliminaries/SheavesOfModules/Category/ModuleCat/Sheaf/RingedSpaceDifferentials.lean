/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RingedSpaceDifferentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Functors
public import Preliminaries.ModulesOnSites.Sheaf.DifferentialsRepresentable
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.ShortComplex.Exact

/-!
# Differentials of ringed spaces

Let `h : X ⟶ S` be a morphism of ringed spaces.

## Main definitions

* `DCAG.Sheaves.RingedSpaceDifferentials.sheafAdjunction`: the adjunction `f⁻¹ ⊣ f_*` for sheaves of
  commutative rings.
* `DCAG.Sheaves.RingedSpaceDifferentials.structureSheafMap`: the map `𝒪_X ⟶ f_* 𝒪_{X'}` of a
  morphism `f : X' ⟶ X`.
* `DCAG.Sheaves.RingedSpaceDifferentials.inverseImageSheaf`: the sheaf `h⁻¹ 𝒪_S`.
* `DCAG.Sheaves.RingedSpaceDifferentials.inverseImageStructureMap`: the map `h⁻¹ 𝒪_S ⟶ 𝒪_X`.
* `DCAG.Sheaves.RingedSpaceDifferentials.SDerivation`: the `S`-derivations of `𝒪_X` with values in
  an `𝒪_X`-module.
* `DCAG.Sheaves.RingedSpaceDifferentials.moduleOfDifferentials`: the sheaf `Ω_{X/S}`.
* `DCAG.Sheaves.RingedSpaceDifferentials.universalDerivation`: the derivation `𝒪_X ⟶ Ω_{X/S}`.
* `DCAG.Sheaves.RingedSpaceDifferentials.modulePullbackComparison`: the map
  `(f' ≫ f)^* M ⟶ f'^* (f^* M)`.

## References

* [Stacks Project, Tag 08RT](https://stacks.math.columbia.edu/tag/08RT)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.Sheaves.RingedSpaceDifferentials

variable {X'' X' X S'' S' S : RingedSpace.{u, u}}

/-- The adjunction `f⁻¹ ⊣ f_*` between sheaves of commutative rings on the two spaces
underlying a morphism of ringed spaces. -/
noncomputable abbrev sheafAdjunction (f : X' ⟶ X) :
    TopCat.Sheaf.pullback CommRingCat.{u} f.hom.base ⊣
      TopCat.Sheaf.pushforward CommRingCat.{u} f.hom.base :=
  TopCat.Sheaf.pullbackPushforwardAdjunction CommRingCat.{u} f.hom.base

/-- The component `f^♯ : 𝒪_X ⟶ f_* 𝒪_{X'}` of a morphism of ringed spaces, read as a
morphism of sheaves of commutative rings on `X`. -/
noncomputable def structureSheafMap (f : X' ⟶ X) :
    X.sheaf ⟶ (TopCat.Sheaf.pushforward CommRingCat.{u} f.hom.base).obj X'.sheaf :=
  ⟨f.hom.c⟩

/-- The inverse image `h⁻¹ 𝒪_S` of the structure sheaf of `S` along a morphism of ringed
spaces `h : X ⟶ S`, a sheaf of commutative rings on `X`. -/
noncomputable abbrev inverseImageSheaf (h : X ⟶ S) : TopCat.Sheaf CommRingCat.{u} X.carrier :=
  (TopCat.Sheaf.pullback CommRingCat.{u} h.hom.base).obj S.sheaf

/-- The structure map `h⁻¹ 𝒪_S ⟶ 𝒪_X` of a morphism of ringed spaces `h : X ⟶ S`: the
morphism adjoint to `h^♯` under `h⁻¹ ⊣ h_*`. -/
noncomputable def inverseImageStructureMap (h : X ⟶ S) : inverseImageSheaf h ⟶ X.sheaf :=
  ((sheafAdjunction h).homEquiv S.sheaf X.sheaf).symm (structureSheafMap h)

/-- `h^♯` is recovered from `h⁻¹ 𝒪_S ⟶ 𝒪_X` by adjunction. -/
theorem homEquiv_inverseImageStructureMap (h : X ⟶ S) :
    (sheafAdjunction h).homEquiv S.sheaf X.sheaf (inverseImageStructureMap h)
      = structureSheafMap h :=
  Equiv.apply_symm_apply _ _

/-- `Der_S(𝒪_X, F)`, the type of *`S`-derivations* of a morphism of ringed spaces
`h : X ⟶ S` with values in a sheaf of `𝒪_X`-modules `F`: a derivation of `𝒪_X` relative to
`h⁻¹ 𝒪_S`, that is, an `inverseImageStructureMap h`-derivation in the sense of Tag 01UN. -/
@[stacks 08RT "S-derivations into an O_X-module: the set Der_S(O_X, F)",
  ega "IV 16.5.1",
  sga "3 VIIA 1.2.0" "more general"]
noncomputable abbrev SDerivation (h : X ⟶ S)
    (F : SheafOfModules.{u} (structureSheafRing X)) :=
  Differentials.SheafDerivation (C := Opens X.carrier) (inverseImageSheaf h) X.sheaf
    (inverseImageStructureMap h) F

/-- The sheaf of relative differentials `Ω_{X/S}` of a morphism of ringed spaces `h : X ⟶ S`:
the sheaf of differentials of `𝒪_X` relative to `h⁻¹ 𝒪_S`. -/
@[stacks 08RT "the sheaf of differentials Omega_{X/S} of X over S"]
noncomputable def moduleOfDifferentials (h : X ⟶ S) :
    SheafOfModules.{u} (structureSheafRing X) :=
  Differentials.moduleOfDifferentials (inverseImageSheaf h) X.sheaf (inverseImageStructureMap h)

/-- The universal relative derivation `d_{X/S} : 𝒪_X ⟶ Ω_{X/S}`. -/
@[stacks 08RT "the universal S-derivation d_{X/S} with which Omega_{X/S} is endowed"]
noncomputable def universalDerivation (h : X ⟶ S) :
    SDerivation h (moduleOfDifferentials h) :=
  Differentials.universalDerivation (inverseImageSheaf h) X.sheaf (inverseImageStructureMap h)

/-- `RingedSpaceModuleAdjunction.homEquiv` is the hom-set bijection of the adjunction
`f^* ⊣ f_*`. -/
theorem homEquiv_eq (f : X' ⟶ X) (F : SheafOfModules.{u} (structureSheafRing X'))
    (G : SheafOfModules.{u} (structureSheafRing X)) :
    RingedSpaceModuleAdjunction.homEquiv f F G
      = (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f).homEquiv G F :=
  rfl

section Functoriality

/-- The canonical map `(f' ≫ f)^* M ⟶ f'^* (f^* M)`: the morphism adjoint to the composite
of the two units of `f^* ⊣ f_*` and `f'^* ⊣ f'_*`, using that
`(f' ≫ f)_* = f_* ∘ f'_*`. -/
noncomputable def modulePullbackComparison (f : X' ⟶ X) (f' : X'' ⟶ X')
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    (RingedSpaceModuleAdjunction.modulePullback (f' ≫ f)).obj M ⟶
      (RingedSpaceModuleAdjunction.modulePullback f').obj
        ((RingedSpaceModuleAdjunction.modulePullback f).obj M) :=
  (RingedSpaceModuleAdjunction.homEquiv (f' ≫ f)
    ((RingedSpaceModuleAdjunction.modulePullback f').obj
      ((RingedSpaceModuleAdjunction.modulePullback f).obj M)) M).symm
    ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f).unit.app M ≫
      (RingedSpaceModuleAdjunction.modulePushforward f).map
        ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f').unit.app
          ((RingedSpaceModuleAdjunction.modulePullback f).obj M)))

/-- The adjoint description of `modulePullbackComparison`. -/
theorem homEquiv_modulePullbackComparison (f : X' ⟶ X) (f' : X'' ⟶ X')
    (M : SheafOfModules.{u} (structureSheafRing X)) :
    (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction (f' ≫ f)).homEquiv M
        ((RingedSpaceModuleAdjunction.modulePullback f').obj
          ((RingedSpaceModuleAdjunction.modulePullback f).obj M))
        (modulePullbackComparison f f' M)
      = (RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f).unit.app M ≫
        (RingedSpaceModuleAdjunction.modulePushforward f).map
          ((RingedSpaceModuleAdjunction.modulePullbackPushforwardAdjunction f').unit.app
            ((RingedSpaceModuleAdjunction.modulePullback f).obj M)) := by
  rw [modulePullbackComparison, homEquiv_eq, Equiv.apply_symm_apply]
  rfl

end Functoriality

end DCAG.Sheaves.RingedSpaceDifferentials

end

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u v w

namespace DCAG.Sheaves.RingedSpaceDifferentials

section Triangle

variable {X Y S : RingedSpace.{u, u}}

/-- Pushforward of sheaves of modules along a morphism of ringed spaces preserves zero
morphisms. -/
instance modulePushforward_preservesZeroMorphisms (f : X ⟶ Y) :
    (RingedSpaceModuleAdjunction.modulePushforward f).PreservesZeroMorphisms where
  map_zero A B := by
    apply (SheafOfModules.forget _).map_injective
    apply PresheafOfModules.hom_ext
    intro U
    rfl

end Triangle

end DCAG.Sheaves.RingedSpaceDifferentials

end
