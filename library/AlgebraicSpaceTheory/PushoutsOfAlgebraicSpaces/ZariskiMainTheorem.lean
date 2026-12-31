/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/ZariskiMainTheorem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperPullbackSquare
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.OpenSubobject
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.QuasiFiniteFactorization
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.HasCompactification
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Permanence
public import Preliminaries.DerivedCategories.ComponentIso
public import SchemeTheory.Descent.EtaleLocal.Properties

/-!
# Compactifications from Zariski's main theorem

## Main results

* `AlgebraicGeometry.Space.HasCompactification.of_mono_of_isProper`: a quasi-compact monomorphism
  locally of finite type into an algebraic space proper over `Y` gives a morphism to `Y` with a
  compactification
* `AlgebraicGeometry.Space.hasCompactification_yoneda_of_isAffine`: a morphism from an affine scheme
  locally of finite type over `S` to a quasi-compact and quasi-separated algebraic space has a
  compactification

## References

* [Stacks Project, Tag 0F4D](https://stacks.math.columbia.edu/tag/0F4D)
* [Stacks Project, Tag 082K](https://stacks.math.columbia.edu/tag/082K)
* [Stacks Project, Tag 0463](https://stacks.math.columbia.edu/tag/0463)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If `m ≫ q` is an immersion then `m` is a monomorphism locally of finite type. -/
private theorem mono_and_isLocallyOfFiniteType_of_comp_isImmersion
    {U W P : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hW : IsAlgebraicSpace B S hS W) (hP : IsAlgebraicSpace B S hS P)
    (m : U ⟶ W) (q : W ⟶ P) (h : IsImmersion B S hS (m ≫ q)) :
    Mono m ∧ IsLocallyOfFiniteType B S hS m :=
  have := mono_of_isImmersion B S hS h
  ⟨mono_of_mono m q,
    isLocallyOfFiniteType_of_comp B S hS hU hW hP m q
      (isLocallyOfFiniteType_of_isImmersion B S hS _ h)⟩

namespace HasCompactification

/-- Let `p : P ⟶ Y` be proper, with `Y` quasi-compact and quasi-separated, and `m : U ⟶ P` a
quasi-compact monomorphism which is locally of finite type.  Then `m ≫ p` has a compactification. -/
theorem of_mono_of_isProper
    {U P Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hU : IsAlgebraicSpace B S hS U)
    (hP : IsAlgebraicSpace B S hS P) (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (m : U ⟶ P) (p : P ⟶ Y) [Mono m] (hmlft : IsLocallyOfFiniteType B S hS m)
    (hmqc : IsQuasiCompact B S hS m) (hp : IsProper B S hS p) :
    HasCompactification B S hS (m ≫ p) := by
  have hPqc : IsQuasiCompactSpace B S hS P :=
    isQuasiCompactSpace_source_of_isQuasiCompact B S hS hY hYqc hp.2.1.2
  have hPqs : IsAbsolutelyQuasiSeparated B S hS P :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hP hYqs
      (isQuasiSeparated_of_isSeparated B S hS hp.1)
  obtain ⟨T', j', π, hT', hj', hj'qc, hπ, hfac⟩ :=
    exists_isOpenImmersion_isFinite_comp_eq_of_isQuasiFinite m hU hP
      ⟨isLocallyQuasiFinite_of_mono B S hS m inferInstance hmlft, hmqc⟩
      (isSeparated_of_mono (B := B) (S := S) (hS := hS) m inferInstance) hPqc hPqs
  have hπp : IsProper B S hS π := ((isFinite_iff_isAffineHom_and_isProper B S hS hT' hP π).mp hπ).2
  refine of_eq ?_ (of_isOpenImmersion_isProper j' (π ≫ p) hT' hj' hj'qc
    (isProper_comp' B S hS π p hP hY hπp hp))
  rw [← Category.assoc, hfac]

end HasCompactification

/-- An affine scheme locally of finite type over `S` has an immersion into a scheme proper over `S`.
-/
private theorem exists_isImmersion_isProper_of_isAffine (V : BigFppfOver B S hS)
    (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (hVft : LocallyOfFiniteType (B.inclusion.map V.hom)) :
    ∃ (P T : BigFppfOver B S hS) (i : V ⟶ P) (π : P ⟶ T), IsImmersion B S hS (yoneda.map i) ∧
      IsProper B S hS (yoneda.map π) ∧ Nonempty (IsTerminal (yoneda.obj T)) := by
  have : IsAffine (B.inclusion.obj V.left) := hV
  obtain ⟨n, ι, hι, hιf⟩ := exists_immersion_projectiveSpace (B.inclusion.map V.hom)
  have hPS : B.Contains (ProjectiveSpace n S) :=
    Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact (ProjectiveSpace n S ↘ S) hS
  let P : BigFppfOver B S hS := siteObject B S hS hPS (ProjectiveSpace n S ↘ S)
  let T : BigFppfOver B S hS := Over.mk (𝟙 (B.obj hS))
  let i : V ⟶ P := Over.homMk (ObjectProperty.homMk ι) (B.inclusion.map_injective hιf)
  let π : P ⟶ T := Over.homMk P.hom (Category.comp_id _)
  refine ⟨P, T, i, π, ?_, isProper_yoneda_map B S hS π (ProjectiveSpace.instIsProperOver n S),
    ⟨(Over.mkIdTerminal (X := B.obj hS)).isTerminalObj yoneda _⟩⟩
  have := inverseImage_isStableUnderBaseChange B S hS
    (P := @AlgebraicGeometry.IsImmersion.{u}) inferInstance
  exact MorphismProperty.relative_map (F := yoneda) hι

/-- Let `V` be an affine scheme locally of finite type over `S`, and `v : V ⟶ Y` a morphism to a
quasi-compact and quasi-separated algebraic space.  Then `v` has a compactification. -/
theorem hasCompactification_yoneda_of_isAffine
    {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
    (hYqc : IsQuasiCompactSpace B S hS Y) (hYqs : IsAbsolutelyQuasiSeparated B S hS Y)
    (V : BigFppfOver B S hS) (hV : IsAffine ((BigFppfOver.toScheme B S hS).obj V))
    (hVft : LocallyOfFiniteType (B.inclusion.map V.hom)) (v : yoneda.obj V ⟶ Y) :
    HasCompactification B S hS v := by
  obtain ⟨P, T, i, π, hι', hπ, ⟨hT⟩⟩ := exists_isImmersion_isProper_of_isAffine V hV hVft
  have hYP : IsAlgebraicSpace B S hS (pullback (hT.from Y) (yoneda.map π)) :=
    isAlgebraicSpace_pullback B S hS _ _ hY (isAlgebraicSpace_yoneda B S hS P)
      (isAlgebraicSpace_yoneda B S hS T)
  have hfst : IsProper B S hS (pullback.fst (hT.from Y) (yoneda.map π)) :=
    isProper_of_isPullback B S hS hYP (isAlgebraicSpace_yoneda B S hS P) hY
      (isAlgebraicSpace_yoneda B S hS T) (IsPullback.of_hasPullback _ _).flip hπ
  let m : yoneda.obj V ⟶ pullback (hT.from Y) (yoneda.map π) :=
    pullback.lift v (yoneda.map i) (hT.hom_ext _ _)
  have hmfst : m ≫ pullback.fst _ _ = v := pullback.lift_fst _ _ _
  have hmsnd : m ≫ pullback.snd _ _ = yoneda.map i := pullback.lift_snd _ _ _
  have hVa : IsAlgebraicSpace B S hS (yoneda.obj V) := isAlgebraicSpace_yoneda B S hS V
  obtain ⟨hmmono, hmlft⟩ := mono_and_isLocallyOfFiniteType_of_comp_isImmersion hVa hYP
    (isAlgebraicSpace_yoneda B S hS P) m _ (hmsnd ▸ hι')
  have hYPqs : IsAbsolutelyQuasiSeparated B S hS (pullback (hT.from Y) (yoneda.map π)) :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hYP hYqs
      (isQuasiSeparated_of_isSeparated B S hS hfst.1)
  have hmqc : IsQuasiCompact B S hS m :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hYP hYPqs
      (isQuasiCompactSpace_yoneda_of_isAffine B S hS V hV) m
  exact HasCompactification.of_eq hmfst
    (HasCompactification.of_mono_of_isProper hVa hYP hY hYqc hYqs m _ hmlft hmqc hfst)

end AlgebraicGeometry.Space
