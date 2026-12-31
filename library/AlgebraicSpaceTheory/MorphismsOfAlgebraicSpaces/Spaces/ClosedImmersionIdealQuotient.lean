/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionIdealQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleUnitEpi
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The quotient of a module by the ideal of a closed subspace

Let $i \colon Z \to X$ be a morphism of algebraic spaces, let `I` be the kernel of its structure
map, and let `F` be an $\mathcal{O}_X$-module.  If `i` is a closed immersion, then the unit of the
adjunction of $i^*$ and $i_*$ gives an isomorphism from $F/IF$ to $i_*i^*F$.

## Main definitions

* `AlgebraicGeometry.Space.kerIdealSmul`: the submodule $IF$ of `F`.
* `AlgebraicGeometry.Space.kerIdealSmulQuotient`: the quotient $F/IF$.
* `AlgebraicGeometry.Space.kerIdealSmulQuotientUnitIso`: the isomorphism from $F/IF$ to $i_*i^*F$.

## Main results

* `AlgebraicGeometry.Space.annihilatedByKerIdeal_kerIdealSmulQuotient`: `I` annihilates $F/IF$.
* `AlgebraicGeometry.Space.isIso_kerIdealSmulQuotientUnitMap`: the map from $F/IF$ to $i_*i^*F$ is
  an isomorphism.

## References

* [Stacks Project, Tag 04CJ](https://stacks.math.columbia.edu/tag/04CJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {Z X : AlgebraicSpaces B S hS}

/-- The submodule $IF$ of an $\mathcal{O}_X$-module `F`, for the kernel `I` of the structure map of
a morphism `i : Z ⟶ X`. -/
abbrev kerIdealSmul (i : Z ⟶ X) (F : Modules.{u, u} B S hS X.1 X.2) : F.Submodule :=
  idealPowSubmodule (SheafOfModules.kerIdeal (structureSharp B S hS i)) 1 F

/-- The product of a section of `I` and a section of `F` over the same étale chart is a section of
$IF$. -/
theorem smul_mem_kerIdealSmul (i : Z ⟶ X) {F : Modules.{u, u} B S hS X.1 X.2}
    {U : (SmallEtale B S hS X.1)ᵒᵖ} {a : (structureRingSheaf B S hS X).obj.obj U}
    (ha : a ∈ (SheafOfModules.kerIdeal (structureSharp B S hS i)).obj U) (m : F.val.obj U) :
    letI : Module ((structureRingSheaf B S hS X).obj.obj U) (F.val.obj U) :=
      (F.val.obj U).isModule
    a • m ∈ (kerIdealSmul B S hS i F).obj U :=
  smul_mem_idealPowSubmodule _
    ((DCAG.Sites.idealPow_one (SheafOfModules.kerIdeal (structureSharp B S hS i))).ge U ha) m

/-- The submodule $IF$ is contained in the kernel of the unit from `F` to $i_*i^*F$. -/
theorem idealSmul_kerIdeal_le_ker_modulePullbackAdjunction_unit (i : Z ⟶ X)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    kerIdealSmul B S hS i F ≤
      SheafOfModules.Submodule.ker ((modulePullbackAdjunction B S hS i).unit.app F) := by
  refine idealPowSubmodule_le _ 1 fun U a ha m ↦ ?_
  have ha' : a ∈ (SheafOfModules.kerIdeal (structureSharp B S hS i)).obj U :=
    (DCAG.Sites.idealPow_one (SheafOfModules.kerIdeal (structureSharp B S hS i))).le U ha
  change ((modulePullbackAdjunction B S hS i).unit.app F).val.app U (a • m) = 0
  rw [map_smul]
  exact annihilatedByKerIdeal_modulePushforward B S hS i ((modulePullback B S hS i).obj F) U a ha'
    _

/-- The quotient $F/IF$ of an $\mathcal{O}_X$-module by the kernel `I` of the structure map of a
morphism `i : Z ⟶ X`. -/
abbrev kerIdealSmulQuotient (i : Z ⟶ X) (F : Modules.{u, u} B S hS X.1 X.2) :
    Modules.{u, u} B S hS X.1 X.2 :=
  cokernel (kerIdealSmul B S hS i F).ι

/-- The map from $F/IF$ to $i_*i^*F$ that the unit induces. -/
def kerIdealSmulQuotientUnitMap (i : Z ⟶ X) (F : Modules.{u, u} B S hS X.1 X.2) :
    kerIdealSmulQuotient B S hS i F ⟶
      (modulePushforward B S hS i).obj ((modulePullback B S hS i).obj F) :=
  cokernel.desc _ ((modulePullbackAdjunction B S hS i).unit.app F)
    ((submodule_ι_comp_eq_zero_iff B S hS X.1 X.2 (kerIdealSmul B S hS i F)
      ((modulePullbackAdjunction B S hS i).unit.app F)).2
      (idealSmul_kerIdeal_le_ker_modulePullbackAdjunction_unit B S hS i F))

/-- The projection to $F/IF$ followed by the induced map is the unit. -/
@[reassoc (attr := simp)]
theorem cokernel_π_comp_kerIdealSmulQuotientUnitMap (i : Z ⟶ X)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    cokernel.π (kerIdealSmul B S hS i F).ι ≫ kerIdealSmulQuotientUnitMap B S hS i F =
      (modulePullbackAdjunction B S hS i).unit.app F :=
  cokernel.π_desc _ _ _

/-- The ideal `I` annihilates $F/IF$. -/
theorem annihilatedByKerIdeal_kerIdealSmulQuotient (i : Z ⟶ X)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    AnnihilatedByKerIdeal B S hS i (kerIdealSmulQuotient B S hS i F) := by
  intro U a ha m
  obtain ⟨T, hT, hsec⟩ :=
    DCAG.SheafOfModules.EpiMono.exists_covering_of_epi
      (cokernel.π (kerIdealSmul B S hS i F).ι) (V := U.unop) m
  refine DCAG.eq_of_isSeparated _ hT fun W g hg ↦ ?_
  obtain ⟨t, ht⟩ := hsec g hg
  change ↑(F.val.obj (op W)) at t
  have hm : (kerIdealSmulQuotient B S hS i F).val.map g.op m =
      (cokernel.π (kerIdealSmul B S hS i F).ι).val.app (op W) t := ht.symm
  refine Eq.trans ?_
    (map_zero (ConcreteCategory.hom
      ((kerIdealSmulQuotient B S hS i F).val.map g.op))).symm
  refine (PresheafOfModules.map_smul (kerIdealSmulQuotient B S hS i F).val g.op a m).trans ?_
  rw [hm]
  refine (((cokernel.π (kerIdealSmul B S hS i F).ι).val.app (op W)).hom.map_smul
    ((structureRingSheaf B S hS X).obj.map g.op a) t).symm.trans ?_
  exact (cokernel_π_app_eq_zero_iff B S hS X.1 X.2 (kerIdealSmul B S hS i F) (op W) _).2
    (smul_mem_kerIdealSmul B S hS i
      ((SheafOfModules.kerIdeal (structureSharp B S hS i)).map_mem g.op ha) t)

/-- For a closed immersion the map from $F/IF$ to $i_*i^*F$ is an isomorphism. -/
theorem isIso_kerIdealSmulQuotientUnitMap (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    IsIso (kerIdealSmulQuotientUnitMap B S hS i F) := by
  have hunit : ∀ G : Modules.{u, u} B S hS X.1 X.2,
      Epi ((modulePullbackAdjunction B S hS i).unit.app G) :=
    epi_modulePullbackAdjunction_unit_of_essImage_of_annihilated B S hS i hi
      fun M hM ↦ essImage_modulePushforward_of_annihilatedByKerIdeal B S hS i hi M hM
  have hepi : Epi (kerIdealSmulQuotientUnitMap B S hS i F) := by
    have h : Epi (cokernel.π (kerIdealSmul B S hS i F).ι ≫
        kerIdealSmulQuotientUnitMap B S hS i F) := by
      rw [cokernel_π_comp_kerIdealSmulQuotientUnitMap]
      exact hunit F
    exact epi_of_epi (cokernel.π (kerIdealSmul B S hS i F).ι) _
  have hQ : IsIso ((modulePullbackAdjunction B S hS i).unit.app
      (kerIdealSmulQuotient B S hS i F)) :=
    (essImage_modulePushforward_iff_isIso_modulePullbackAdjunction_unit B S hS i hi _).1
      ((essImage_modulePushforward_iff B S hS i hi _).2
        (annihilatedByKerIdeal_kerIdealSmulQuotient B S hS i F))
  have hfac : kerIdealSmulQuotientUnitMap B S hS i F ≫
      (modulePullback B S hS i ⋙ modulePushforward B S hS i).map
        (cokernel.π (kerIdealSmul B S hS i F).ι) =
      (modulePullbackAdjunction B S hS i).unit.app (kerIdealSmulQuotient B S hS i F) := by
    refine (cancel_epi (cokernel.π (kerIdealSmul B S hS i F).ι)).1 ?_
    rw [← Category.assoc, cokernel_π_comp_kerIdealSmulQuotientUnitMap]
    exact (modulePullbackAdjunction B S hS i).unit_naturality
      (cokernel.π (kerIdealSmul B S hS i F).ι)
  have hmono : Mono (kerIdealSmulQuotientUnitMap B S hS i F) :=
    have : Mono ((modulePullbackAdjunction B S hS i).unit.app
        (kerIdealSmulQuotient B S hS i F)) := IsIso.mono_of_iso _
    mono_of_mono_fac hfac
  exact isIso_of_mono_of_epi _

/-- For a closed immersion `i : Z ⟶ X` with ideal `I` and an $\mathcal{O}_X$-module `F`, the
isomorphism from $F/IF$ to $i_*i^*F$ that the unit induces. -/
@[stacks 04CJ "part (1): the unit identifies the quotient by the defining ideal with the direct \
  image of the inverse image"]
def kerIdealSmulQuotientUnitIso (i : Z ⟶ X) (hi : IsClosedImmersion B S hS i.hom)
    (F : Modules.{u, u} B S hS X.1 X.2) :
    kerIdealSmulQuotient B S hS i F ≅
      (modulePushforward B S hS i).obj ((modulePullback B S hS i).obj F) :=
  have := isIso_kerIdealSmulQuotientUnitMap B S hS i hi F
  asIso (kerIdealSmulQuotientUnitMap B S hS i F)

/-- The projection to $F/IF$ followed by the isomorphism to $i_*i^*F$ is the unit. -/
@[stacks 04CJ "part (1): the isomorphism is the one induced by the unit of the adjunction"]
theorem cokernel_π_comp_kerIdealSmulQuotientUnitIso_hom (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (F : Modules.{u, u} B S hS X.1 X.2) :
    cokernel.π (kerIdealSmul B S hS i F).ι ≫
        (kerIdealSmulQuotientUnitIso B S hS i hi F).hom =
      (modulePullbackAdjunction B S hS i).unit.app F :=
  cokernel_π_comp_kerIdealSmulQuotientUnitMap B S hS i F

end AlgebraicGeometry.Space

end
