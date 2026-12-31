/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EffectiveCartierSupportedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierComplement
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompIsoEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportedQuotientNoSupportedSections
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange

/-!
# The structure sheaf has no sections supported on an effective Cartier divisor

## Main results

* `AlgebraicGeometry.Space.hasNoSectionsSupportedIn_structureSheaf_of_isEffectiveCartierDivisor`: a
  section of `𝒪_X` with support in an effective Cartier divisor is zero.

## References

* [Stacks Project, Tag 083S](https://stacks.math.columbia.edu/tag/083S)
* [Stacks Project, Tag 083B](https://stacks.math.columbia.edu/tag/083B)
* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

/-- A morphism of schemes with a monomorphism of structure sheaves is injective on global sections.
-/
private theorem injective_appTop_of_mono_c {A Y : Scheme.{u}} (f : A ⟶ Y) (h : Mono f.c) :
    Function.Injective f.appTop.hom :=
  (ConcreteCategory.mono_iff_injective_of_preservesPullback (f.app ⊤)).mp
    ((NatTrans.mono_iff_mono_app f.c).mp h (op ⊤))

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction of an étale chart `W` to the complement of a closed subspace `D` maps to points
outside `D`. -/
private theorem imageInOpen_openComplement (X : AlgebraicSpaces B S hS)
    (D : ClosedSubspaces B S hS X.1) (hU : IsOpenImmersion B S hS (openComplement B S hS D.1).ι)
    (W W' : SmallEtale B S hS X.1) (i : W' ⟶ W)
    (e : yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W') ⟶ yoneda.obj (hU.rep.pullback W.1.hom))
    (he : yoneda.map ((SmallEtale.toOver B S hS X.1).map i) =
      e ≫ yoneda.map (hU.rep.snd W.1.hom)) :
    ImageInOpen B S hS X.1
      (pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom ⁻¹'
        (subspacePointSet B S hS X.1 D.1)ᶜ) i := by
  intro y
  have key : pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom
        (pointsMap B S hS _ (yoneda.map ((SmallEtale.toOver B S hS X.1).map i)) y) =
      pointsMap B S hS _ (openComplement B S hS D.1).ι
        (pointsMap B S hS _ (e ≫ hU.rep.fst W.1.hom) y) := by
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply, he, Category.assoc, Category.assoc,
      hU.rep.w W.1.hom]
  rw [Set.mem_preimage, key]
  exact (range_pointsMap_ι_openComplement B S hS D.1).le (Set.mem_range_self _)

/-- Let `D` be an effective Cartier divisor on an algebraic space `X`.  Then every section of `𝒪_X`
over an étale chart with support in `D` is zero. -/
theorem hasNoSectionsSupportedIn_structureSheaf_of_isEffectiveCartierDivisor
    (X : AlgebraicSpaces B S hS) (D : ClosedSubspaces B S hS X.1)
    (hD : IsEffectiveCartierDivisor B S hS X D) :
    HasNoSectionsSupportedIn B S hS X (subspacePointSet B S hS X.1 D.1)
      (SheafOfModules.unit (structureRingSheaf B S hS X)) := by
  have hU : IsOpenImmersion B S hS (openComplement B S hS D.1).ι :=
    (isOpenSubspace_openComplement B S hS X.2 D.1 D.2).2
  refine fun W s hs ↦ ?_
  have hoi : _root_.AlgebraicGeometry.IsOpenImmersion
      ((BigFppfOver.toScheme B S hS).map (hU.rep.snd W.1.hom)) := hU.property_snd W.1.hom
  let W' : SmallEtale B S hS X.1 :=
    ⟨CostructuredArrow.mk (yoneda.map (hU.rep.snd W.1.hom) ≫ W.1.hom),
      etale_comp_of_scheme B S hS (hU.rep.snd W.1.hom) W.1.hom inferInstance W.2⟩
  let i : W' ⟶ W := ObjectProperty.homMk (CostructuredArrow.homMk (hU.rep.snd W.1.hom) rfl)
  have hzero : (SheafOfModules.unit (structureRingSheaf B S hS X)).val.map i.op s = 0 :=
    restrict_eq_zero_of_sectionSupportedIn_of_imageInOpen B S hS X
      (subspacePointSet B S hS X.1 D.1) (SheafOfModules.unit (structureRingSheaf B S hS X))
      W s hs W' i (imageInOpen_openComplement B S hS X D hU W W' i (𝟙 _) (Category.id_comp _).symm)
  have hmono : Mono ((BigFppfOver.toScheme B S hS).map (hU.rep.snd W.1.hom)).c :=
    (isSchemeTheoreticallyDense_iff_forall_chart_mono_c B S hS (openComplement B S hS D.1) hU).1
      (isSchemeTheoreticallyDense_openComplement_of_isEffectiveCartierDivisor B S hS X D hD) W
  exact injective_appTop_of_mono_c _ hmono (hzero.trans (map_zero _).symm)

end Space

end AlgebraicGeometry

end
