/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/FinitePresentationFromCoherence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationTransport
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A coherent sheaf of modules on a site is of finite presentation

## Main results

* `DCAG.SheafOfModules.FinitePresentationTransport.hasFiniteGlobalPresentation_of_functor`: a
  functor which preserves colimits and the structure sheaf preserves finite global presentations.
* `DCAG.SheafOfModules.FinitePresentationTransport.hasFiniteGlobalPresentation_overMap`: the
  restriction along `X ⟶ Y` of a module with a finite global presentation over `Y` has one over `X`.
* `SheafOfModules.isFinitePresentationOnSite_of_isCoherentOnSite`: a coherent sheaf of modules is of
  finite presentation.

## Implementation notes

The last result is not an instance: there are instances from coherent and from finitely presented to
quasi-coherent, and it would give a second way.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w

namespace DCAG.SheafOfModules.FinitePresentationTransport

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Let `F` be a functor on sheaves of modules which preserves colimits and zero morphisms and maps
the structure sheaf to the structure sheaf and `M` to `N`, all in a larger universe.  If `M` has a
finite global presentation, so has `N`. -/
theorem hasFiniteGlobalPresentation_of_functor
    {C' : Type u} [Category.{v} C'] {J' : GrothendieckTopology C'} {R' : Sheaf J' RingCat.{w}}
    (M : SheafOfModules.{w} R) (N : SheafOfModules.{w} R')
    {F : SheafOfModules.{max u v w} R ⥤ SheafOfModules.{max u v w} R'}
    (hF : PreservesColimitsOfSize.{max u v w, max u v w} F)
    (hF₀ : F.PreservesZeroMorphisms)
    (η₁ : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (SheafOfModules.unit R)) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} (SheafOfModules.unit R'))
    (ηM : F.obj (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} M) ≅
      SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} N) :
    M.HasFiniteGlobalPresentation → N.HasFiniteGlobalPresentation := by
  classical
  have := hF
  have := hF₀
  let _ : PreservesColimitsOfSize.{0, 0} F := preservesColimitsOfSize_shrink F
  rintro ⟨n, k, P, Q, ι, κ, hP, hQ, a, b, hab, hc⟩
  have key : ∀ {m : ℕ} {T : SheafOfModules.{max u v w} R}
      (t : Fin m → (SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w}
        (SheafOfModules.unit R) ⟶ T)),
      Nonempty (IsColimit (Cofan.mk T t)) →
        Nonempty (IsColimit (Cofan.mk (F.obj T) fun i ↦ η₁.inv ≫ F.map (t i))) := by
    rintro m T t ⟨h⟩
    exact ⟨DCAG.SheafOfModules.GlobalPresentationTransport.isColimitCofanPrecompose η₁.symm _
      ((Cofan.isColimitMapCoconeEquiv F _ (Cofan.mk T t)).toFun (isColimitOfPreserves F h))⟩
  let b' : F.obj P ⟶ SheafOfModules.uliftForPresentation.{u, v, w, w, max u v w} N :=
    F.map b ≫ ηM.hom
  have hmap : F.map a ≫ F.map b = 0 := by simpa using congrArg F.map hab
  have hab' : F.map a ≫ b' = 0 := by simp [b', reassoc_of% hmap]
  have hc' : IsColimit (CokernelCofork.ofπ b' hab') :=
    IsColimit.ofIsoColimit (CokernelCofork.mapIsColimit _ hc.some F) (Cofork.ext ηM (by simp [b']))
  exact ⟨n, k, F.obj P, F.obj Q, _, _, key ι hP, key κ hQ, F.map a, b', hab', ⟨hc'⟩⟩

/-- If `M` has a finite global presentation over `Y`, it has one over every `X ⟶ Y`. -/
theorem hasFiniteGlobalPresentation_overMap (M : SheafOfModules.{w} R) {X Y : C} (f : X ⟶ Y)
    (h : (M.over Y).HasFiniteGlobalPresentation) : (M.over X).HasFiniteGlobalPresentation := by
  have hW : ∀ W : C, HasSheafify (J.over W) AddCommGrpCat.{max u v w} ∧
      (J.over W).WEqualsLocallyBijective AddCommGrpCat.{max u v w} := fun W ↦
    ⟨GrothendieckTopology.hasSheafify_addCommGrpCat.{max u v w, v, max u v} (J.over W),
      AlgebraicGeometry.SheafOfModules.wEqualsLocallyBijective_addCommGrpCat.{max u v w,
        max u v, v} (J.over W)⟩
  have := (hW X).1
  have := (hW X).2
  have := (hW Y).1
  have := (hW Y).2
  have hF : PreservesColimitsOfSize.{max u v w, max u v w}
      (SheafOfModules.overMap.{max u v w} R f) :=
    DCAG.SheafOfModules.overMap_preservesColimits.{u, v, max u v w, w} R f
  have hF₀ : (SheafOfModules.overMap.{max u v w} R f).PreservesZeroMorphisms := ⟨fun _ _ ↦ rfl⟩
  have hη₁ : (SheafOfModules.overMap.{max u v w} R f).obj
      (SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
        (SheafOfModules.unit (R.over Y))) ≅
      SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w}
        (SheafOfModules.unit (R.over X)) :=
    GlobalPresentationTransport.pushforwardUliftIso.{max u v, v, w, max u v w}
        (Sheaf.pushforwardOverMapIso R f).inv (SheafOfModules.unit (R.over Y)) ≪≫
      SheafOfModules.uliftForPresentationMapIso.{max u v, v, w, w, max u v w}
        (SheafOfModules.overMapUnitIso f)
  have hηM : (SheafOfModules.overMap.{max u v w} R f).obj
      (SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w} (M.over Y)) ≅
      SheafOfModules.uliftForPresentation.{max u v, v, w, w, max u v w} (M.over X) :=
    GlobalPresentationTransport.pushforwardUliftIso.{max u v, v, w, max u v w}
        (Sheaf.pushforwardOverMapIso R f).inv (M.over Y) ≪≫
      SheafOfModules.uliftForPresentationMapIso.{max u v, v, w, w, max u v w}
        ((SheafOfModules.overFunctorMap R f).app M)
  exact hasFiniteGlobalPresentation_of_functor.{max u v, v, w} (M.over Y) (M.over X)
    (F := SheafOfModules.overMap.{max u v w} R f) hF hF₀ hη₁ hηM h

end DCAG.SheafOfModules.FinitePresentationTransport

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- A coherent sheaf of modules on a site is of finite presentation. -/
@[ega "0 5.3.2" "more general"]
theorem isFinitePresentationOnSite_of_isCoherentOnSite (M : SheafOfModules.{w} R)
    (hM : IsCoherentOnSite M) : M.IsFinitePresentationOnSite := by
  classical
  have := hM
  obtain ⟨K, Z, hZ, hpres⟩ := exists_coversTop_hasFiniteGlobalPresentation M
  refine ⟨fun W ↦ ?_⟩
  refine ⟨{g : Over W // (Sieve.ofObjects Z W) g.hom}, fun a ↦ a.1.left, fun a ↦ a.1.hom,
    ?_, ?_⟩
  · refine J.superset_covering (fun X g hg ↦ ?_) (hZ W)
    rw [Sieve.mem_ofArrows_iff]
    exact ⟨⟨Over.mk g, hg⟩, 𝟙 X, by simp⟩
  · intro a
    obtain ⟨k, ⟨b⟩⟩ := (Sieve.mem_ofObjects_iff Z a.1.hom).mp a.2
    exact DCAG.SheafOfModules.FinitePresentationTransport.hasFiniteGlobalPresentation_overMap
      M b (hpres k)

end SheafOfModules
