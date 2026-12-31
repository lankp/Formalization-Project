/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/RingedSiteComparison.lean and
StacksFrontier/Topology/Sheaves/Cohomology/PseudoCoherence/RingedSiteComparisonConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.CohomologyOnSites.Localization.RestrictionOfModules
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherentObjects
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.SitesAndSheaves.GlobalSections
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
import Mathlib.CategoryTheory.Sites.Abelian
import Mathlib.CategoryTheory.Sites.EpiMono
import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.RingedSiteComparison
import Preliminaries.ModulesOnSites.Sheaf.Abelian
import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite

/-!
# Pseudo-coherence on a ringed space and on its site of opens

Let `X` be a ringed space. A complex of `O_X`-modules is `m`-pseudo-coherent on `X` if and only if
it is `m`-pseudo-coherent on the ringed site of opens of `X`, and the same holds for the objects of
the derived category.

## Main results

* `AlgebraicGeometry.RingedSpace.isPseudoCoherentComplexFrom_ringedSite_iff` and
  `AlgebraicGeometry.RingedSpace.isPseudoCoherentFrom_ringedSite_iff`: the comparison for
  complexes and for objects of the derived category.

## References

* [Stacks Project, Tag 08CB](https://stacks.math.columbia.edu/tag/08CB)
* [Stacks Project, Tag 08FT](https://stacks.math.columbia.edu/tag/08FT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits StrictlyPerfect TopologicalSpace

universe u d

namespace AlgebraicGeometry.RingedSpace

section Transport

variable (X : RingedSpace.{u, u}) (U : Opens X.carrier)

/-- The equivalence from the modules on the open subspace `U` to the modules on the slice of the
site of opens over `U`. It is reducible, since the instances for an equivalence are used. -/
abbrev restrictBackward :
    OXMod.{u, u} (X.restrict U.isOpenEmbedding) ⥤
      SheafOfModules.{u} ((structureSheafOfRings X).over U) :=
  (sheafOfModulesEquivRestrict.{u} X U).inverse

/-- The equivalence from the modules on `U` to the modules on the slice over `U` is additive. -/
instance restrictBackward_additive : (restrictBackward X U).Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The equivalence from the modules on `U` to the modules on the slice over `U` takes `O_U` to the
structure sheaf of the slice. -/
def restrictBackwardUnitIso :
    SheafOfModules.unit ((structureSheafOfRings X).over U) ≅
      (restrictBackward X U).obj
        (SheafOfModules.unit (structureSheafOfRings (X.restrict U.isOpenEmbedding))) :=
  (Opens.sheafOfModulesEquivOverInverseUnit U (structureSheafOfRings X)).symm

/-- Restriction to `U` followed by the equivalence with the modules on the slice over `U` is
restriction to the slice. -/
def restrictModulesCompBackwardIso :
    restrictModules.{u} X U ⋙ restrictBackward X U ≅
      SheafOfModules.overFunctor.{u} (structureSheafOfRings X) U :=
  Functor.isoWhiskerRight (restrictModulesIsoOverComp X U).symm (restrictBackward X U) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (sheafOfModulesEquivRestrict.{u} X U).unitIso.symm ≪≫
    Functor.rightUnitor _

/-- The restriction of a complex to `U` corresponds to its restriction to the slice over `U`. -/
def restrictComplexBackwardIso (E : CochainComplex (OXMod.{u, u} X) ℤ) :
    ((restrictBackward X U).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictComplex E U) ≅
      (DCAG.SheafOfModules.ringedSite X.sheaf).restrictComplex E U :=
  (Functor.mapHomologicalComplexCompIso (restrictModulesCompBackwardIso X U)
    (ComplexShape.up ℤ)).app E

/-- The restriction of `E` to the slice over `W` receives a map from a strictly perfect complex
which is an isomorphism on cohomology above `m` and an epimorphism in degree `m`. -/
def HasSiteApproximation (X : RingedSpace.{u, u}) (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ)
    (W : Opens X.carrier) : Prop :=
  ∃ P : CochainComplex (SheafOfModules.{u} ((structureSheafOfRings X).over W)) ℤ,
    _root_.IsStrictlyPerfect ((structureSheafOfRings X).over W) P ∧
    ∃ α : P ⟶ (DCAG.SheafOfModules.ringedSite X.sheaf).restrictComplex E W,
      (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
      Epi (HomologicalComplex.homologyMap α m)

/-- An approximation of `E|_U` by a strictly perfect complex on the ringed space `U` gives one on
the slice over `U`. -/
theorem hasSiteApproximation_of_space (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ)
    {P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ}
    (hP : StrictlyPerfect.IsStrictlyPerfect P) (α : P ⟶ restrictComplex E U)
    (hiso : ∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j))
    (hepi : Epi (HomologicalComplex.homologyMap α m)) :
    HasSiteApproximation X E m U :=
  ⟨_, SheafOfModules.isStrictlyPerfect_map (restrictBackward X U)
    (restrictBackwardUnitIso X U).symm ((isStrictlyPerfect_iff _ P).1 hP), _,
    isIso_and_epi_homologyMap_map_comp (restrictBackward X U) α
      (restrictComplexBackwardIso X U E) m hiso hepi⟩

/-- An approximation of `E` by a strictly perfect complex on the slice over `U` gives one on the
ringed space `U`. -/
theorem hasSpaceApproximation_of_site (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ)
    (h : HasSiteApproximation X E m U) :
    ∃ P : CochainComplex (OXMod.{u, u} (X.restrict U.isOpenEmbedding)) ℤ,
      StrictlyPerfect.IsStrictlyPerfect P ∧
      ∃ α : P ⟶ restrictComplex E U,
        (∀ j : ℤ, m < j → IsIso (HomologicalComplex.homologyMap α j)) ∧
        Epi (HomologicalComplex.homologyMap α m) := by
  obtain ⟨P, hP, α, hiso, hepi⟩ := h
  let Φ := sheafOfModulesEquivRestrict.{u} X U
  have : Φ.functor.Additive := Functor.additive_of_preserves_binary_products _
  exact ⟨_, (isStrictlyPerfect_iff (X.restrict U.isOpenEmbedding) _).2
    (SheafOfModules.isStrictlyPerfect_map Φ.functor
      (Φ.functor.mapIso (restrictBackwardUnitIso X U) ≪≫ Φ.counitIso.app _) hP), _,
    isIso_and_epi_homologyMap_map_comp Φ.functor α
      ((Φ.functor.mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
        (restrictComplexBackwardIso X U E).symm ≪≫
        (Φ.mapHomologicalComplex (ComplexShape.up ℤ)).counitIso.app _) m hiso hepi⟩

end Transport

variable (X : RingedSpace.{u, u})

/-- An approximation on the slice over `U` restricts to one on the slice over a smaller open. -/
theorem hasSiteApproximation_mono (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ)
    {U W : Opens X.carrier} (hWU : W ≤ U) (h : HasSiteApproximation X E m U) :
    HasSiteApproximation X E m W := by
  obtain ⟨P, hP, α, hiso, hepi⟩ := h
  let F := SheafOfModules.overMap.{u} (structureSheafOfRings X) (homOfLE hWU)
  have : F.Additive := ⟨by intros; ext V; rfl⟩
  have : PreservesFiniteLimits F :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteLimits (homOfLE hWU)
  have : PreservesFiniteColimits F :=
    DCAG.SheafOfModules.LocalCokernel.overMap_preservesFiniteColimits (homOfLE hWU)
  exact ⟨_, SheafOfModules.isStrictlyPerfect_map F
    (SheafOfModules.overMapUnitIso.{u} (R := structureSheafOfRings X) (homOfLE hWU)) hP, _,
    isIso_and_epi_homologyMap_map_comp F α ((Functor.mapHomologicalComplexCompIso
      (SheafOfModules.overFunctorMap.{u} (structureSheafOfRings X) (homOfLE hWU))
      (ComplexShape.up ℤ)).app E) m hiso hepi⟩

/-- A complex of `O_X`-modules which is `m`-pseudo-coherent on `X` is `m`-pseudo-coherent on the
site of opens of `X`. -/
theorem isPseudoCoherentComplexFrom_ringedSite
    (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ) (h : IsPseudoCoherentComplexFrom E m) :
    (DCAG.SheafOfModules.ringedSite X.sheaf).IsPseudoCoherentComplexFrom E m := by
  intro U₀
  refine ⟨fun {W} _ ↦ HasSiteApproximation X E m W, fun x hx ↦ ?_, fun {W} f hf ↦ hf⟩
  obtain ⟨Ux, hxUx, P, hP, α, hiso, hepi⟩ := h x
  exact ⟨U₀ ⊓ Ux, homOfLE inf_le_left, ⟨U₀ ⊓ Ux, 𝟙 _, homOfLE inf_le_left,
    hasSiteApproximation_mono X E m inf_le_right
      (hasSiteApproximation_of_space X Ux E m hP α hiso hepi), Category.id_comp _⟩, hx, hxUx⟩

/-- A complex of `O_X`-modules which is `m`-pseudo-coherent on the site of opens of `X` is
`m`-pseudo-coherent on `X`. -/
theorem isPseudoCoherentComplexFrom_of_ringedSite (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ)
    (h : (DCAG.SheafOfModules.ringedSite X.sheaf).IsPseudoCoherentComplexFrom E m) :
    IsPseudoCoherentComplexFrom E m := by
  intro x
  obtain ⟨S, hS, hdata⟩ := h ⊤
  obtain ⟨V, f, ⟨V₀, b, f₀, hf₀, -⟩, hxV⟩ := hS x (Set.mem_univ x)
  exact ⟨V₀, (leOfHom b) hxV, hasSpaceApproximation_of_site X V₀ E m (hdata f₀ hf₀)⟩

/-- A complex of `O_X`-modules is `m`-pseudo-coherent on the site of opens of `X` if and only if it
is `m`-pseudo-coherent on `X`. -/
theorem isPseudoCoherentComplexFrom_ringedSite_iff (E : CochainComplex (OXMod.{u, u} X) ℤ) (m : ℤ) :
    (DCAG.SheafOfModules.ringedSite X.sheaf).IsPseudoCoherentComplexFrom E m ↔
      IsPseudoCoherentComplexFrom E m :=
  ⟨isPseudoCoherentComplexFrom_of_ringedSite X E m, isPseudoCoherentComplexFrom_ringedSite X E m⟩

variable [HasDerivedCategory.{d} (OXMod.{u, u} X)]

/-- The derived category of `O_X`-modules is the derived category of modules on the site of opens
of `X`. -/
local instance hasDerivedCategoryRingedSite : HasDerivedCategory.{d}
    (SheafOfModules.{u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (DCAG.SheafOfModules.ringedSite X.sheaf).O)) :=
  inferInstanceAs (HasDerivedCategory.{d} (OXMod.{u, u} X))

/-- An object of `D(O_X)` which is `m`-pseudo-coherent on `X` is `m`-pseudo-coherent on the site of
opens of `X`. -/
theorem isPseudoCoherentFrom_ringedSite (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ)
    (h : IsPseudoCoherentFrom E m) :
    (DCAG.SheafOfModules.ringedSite X.sheaf).IsPseudoCoherentFrom E m := by
  obtain ⟨K, hK, ⟨e⟩⟩ := h
  exact ⟨K, isPseudoCoherentComplexFrom_ringedSite X K m hK, ⟨e⟩⟩

/-- An object of `D(O_X)` is `m`-pseudo-coherent on the site of opens of `X` if and only if it is
`m`-pseudo-coherent on `X`. -/
theorem isPseudoCoherentFrom_ringedSite_iff (E : DerivedCategory (OXMod.{u, u} X)) (m : ℤ) :
    (DCAG.SheafOfModules.ringedSite X.sheaf).IsPseudoCoherentFrom E m ↔
      IsPseudoCoherentFrom E m := by
  refine ⟨fun h ↦ ?_, isPseudoCoherentFrom_ringedSite X E m⟩
  obtain ⟨K, hK, ⟨e⟩⟩ := h
  exact ⟨K, isPseudoCoherentComplexFrom_of_ringedSite X K m hK, ⟨e⟩⟩

end AlgebraicGeometry.RingedSpace

end
