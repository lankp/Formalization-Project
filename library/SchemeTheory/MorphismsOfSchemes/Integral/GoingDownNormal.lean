/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Integral/GoingDownNormal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.RingTheory.IntegralClosure.GoingDown
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalFibre
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.PropertiesOfSchemes.NormalCoproduct

/-!
# Going down for integral morphisms of normal schemes

## Main results

* `AlgebraicGeometry.generalizingMap_base_of_isIntegralHom_of_isNormal`: an integral morphism of
  locally Noetherian normal schemes that takes generic points to generic points lifts
  generalizations.

## References

* [Stacks Project, Tag 037F](https://stacks.math.columbia.edu/tag/037F)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A dominant integral morphism of integral affine schemes with normal target lifts
generalizations. -/
private lemma generalizingMap_base_of_isIntegralHom_affine {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsAffine X] [IsAffine Y] [IsIntegral X] [IsIntegral Y] [IsNormal Y] [IsIntegralHom f]
    [IsDominant f] : GeneralizingMap f.base := by
  have : Nonempty X := IsIntegral.nonempty
  have : Nonempty Y := IsIntegral.nonempty
  have : Nonempty (⊤ : X.Opens) := ⟨⟨Classical.choice (IsIntegral.nonempty : Nonempty X), by simp⟩⟩
  have : Nonempty (⊤ : Y.Opens) := ⟨⟨Classical.choice (IsIntegral.nonempty : Nonempty Y), by simp⟩⟩
  have _ : IsDomain Γ(Y, ⊤) := IsIntegral.component_integral ⊤
  have _ : IsDomain Γ(X, ⊤) := IsIntegral.component_integral ⊤
  have _ : IsIntegrallyClosed Γ(Y, ⊤) :=
    (isNormal_iff_forall_affineOpen_normal Y).mp inferInstance ⟨⊤, isAffineOpen_top Y⟩ inferInstance
  have _ : IsSchemeTheoreticallyDominant f := .of_isDominant f
  have hinj : Function.Injective f.appTop.hom := f.app_injective ⊤
  algebraize [f.appTop.hom]
  have _ : FaithfulSMul Γ(Y, ⊤) Γ(X, ⊤) :=
    (faithfulSMul_iff_algebraMap_injective _ _).mpr hinj
  have hInt : f.appTop.hom.IsIntegral := f.isIntegral_app ⊤ (isAffineOpen_top Y)
  have _ : Algebra.IsIntegral Γ(Y, ⊤) Γ(X, ⊤) :=
    algebraMap_isIntegral_iff.mp (by simpa only [RingHom.algebraMap_toAlgebra] using hInt)
  have _ : Algebra.HasGoingDown Γ(Y, ⊤) Γ(X, ⊤) := inferInstance
  have _ := HasRingHomProperty.of_isZariskiLocalAtSource_of_isZariskiLocalAtTarget.{u}
    (topologically GeneralizingMap)
  change (topologically GeneralizingMap) f
  exact (HasRingHomProperty.iff_of_isAffine (P := topologically GeneralizingMap)).mpr
    (Algebra.HasGoingDown.iff_generalizingMap_primeSpectrumComap.mp inferInstance)

/-- The inclusion of a summand in a coproduct of schemes is a closed immersion. -/
lemma isClosedImmersion_sigma_ι {ι : Type u} (X : ι → Scheme.{u}) (i : ι) :
    IsClosedImmersion (Sigma.ι X i) := by
  refine IsClosedImmersion.of_isPreimmersion (Sigma.ι X i) ?_
  have h : (⇑(Sigma.ι X i) : X i → (∐ X : Scheme.{u})) = sigmaMk X ∘ Sigma.mk i :=
    funext fun x ↦ (sigmaMk_mk X i x).symm
  rw [h]
  exact ((sigmaMk X).isClosedEmbedding.comp Topology.IsClosedEmbedding.sigmaMk).isClosed_range

/-- A point that an injective morphism takes to a generic point is generic. -/
private lemma mem_genericPoints_of_injective {X Y : Scheme.{u}} (j : X ⟶ Y)
    (hinj : Function.Injective j.base) {x : X} (hx : j.base x ∈ genericPoints Y) :
    x ∈ genericPoints X := by
  rw [mem_genericPoints_iff_isMax] at hx ⊢
  intro b hb
  have hspec : j.base b ⤳ j.base x := (Scheme.le_iff_specializes.mp hb).map j.continuous
  exact le_of_eq (hinj (hspec.antisymm
    (Scheme.le_iff_specializes.mp (hx (Scheme.le_iff_specializes.mpr hspec)))).eq)

/-- Every point of a locally Noetherian normal scheme lies in an open and closed integral normal
subscheme. -/
private lemma exists_isIntegral_isNormal_isClosedImmersion (Y : Scheme.{u})
    [IsLocallyNoetherian Y] [IsNormal Y] (y : Y) :
    ∃ (Z : Scheme.{u}) (_ : IsIntegral Z) (_ : IsNormal Z) (k : Z ⟶ Y) (_ : IsOpenImmersion k)
      (_ : IsClosedImmersion k) (z : Z), k.base z = y := by
  obtain ⟨ι, Z, hN, hZ, ⟨e⟩⟩ := (isNormal_iff_exists_iso_coproduct_integral_normal Y).mp
    inferInstance
  obtain ⟨⟨i, z⟩, hz⟩ := (sigmaMk Z).surjective (e.hom.base y)
  have _ := isClosedImmersion_sigma_ι Z i
  refine ⟨Z i, hZ i, hN i, Sigma.ι Z i ≫ e.inv, inferInstance, inferInstance, z, ?_⟩
  change e.inv.base (Sigma.ι Z i |>.base z) = y
  rw [← sigmaMk_mk, hz]
  exact congr($(e.hom_inv_id).base y)

/-- Every point of a locally Noetherian normal scheme has an integral normal affine neighbourhood.
-/
private lemma exists_isIntegral_isNormal_affine_nhd (Y : Scheme.{u}) [IsLocallyNoetherian Y]
    [IsNormal Y] (y : Y) :
    ∃ (V : Scheme.{u}) (_ : IsAffine V) (_ : IsIntegral V) (_ : IsNormal V) (j : V ⟶ Y)
      (_ : IsOpenImmersion j) (v : V), j.base v = y := by
  obtain ⟨Z, _, _, k, _, -, z, hz⟩ := exists_isIntegral_isNormal_isClosedImmersion Y y
  obtain ⟨U, hzU⟩ := Z.isBasis_affineOpens.isOpenCover.exists_mem z
  let V : Z.Opens := U.1
  have _ : IsAffine V.toScheme := U.2
  have _ : Nonempty V.toScheme := ⟨⟨z, hzU⟩⟩
  have _ : IsIntegral V.toScheme := isIntegral_of_isOpenImmersion V.ι
  have _ : IsNormal V.toScheme := isNormal_of_isOpenImmersion V.ι
  exact ⟨V.toScheme, inferInstance, inferInstance, inferInstance, V.ι ≫ k, inferInstance,
    ⟨z, hzU⟩, hz⟩

/-- Let `d : Z ⟶ V` be a morphism of integral schemes and `j : V ⟶ Y` injective. If `d ≫ j` takes
the generic point of `Z` to a generic point of `Y`, then `d` is dominant. -/
private lemma isDominant_of_comp_injective {Z V Y : Scheme.{u}} [IsIntegral Z] [IsIntegral V]
    (d : Z ⟶ V) (j : V ⟶ Y) (hj : Function.Injective j.base)
    (h : (d ≫ j).base (genericPoint Z) ∈ genericPoints Y) : IsDominant d :=
  ((tfae_isDominant_of_isIntegral d).out 2 1).mp (by
    simpa only [genericPoints_eq_singleton, Set.mem_singleton_iff] using
      mem_genericPoints_of_injective j hj (Scheme.Hom.comp_apply d j _ ▸ h))

/-- Let `f : X ⟶ Y` be an integral morphism of locally Noetherian normal schemes that takes generic
points to generic points. Then `f` lifts generalizations. -/
theorem generalizingMap_base_of_isIntegralHom_of_isNormal {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsIntegralHom f] [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [IsNormal X] [IsNormal Y]
    (hgen : ∀ x : X, x ∈ genericPoints X → f.base x ∈ genericPoints Y) :
    GeneralizingMap f.base := by
  intro x y hy
  obtain ⟨V, _, _, _, j, _, v, hv⟩ := exists_isIntegral_isNormal_affine_nhd Y (f.base x)
  obtain ⟨w, hwv, hw⟩ := j.isOpenEmbedding.generalizingMap (show y ⤳ j.base v from hv ▸ hy)
  obtain ⟨xV, hxV, hxVv⟩ :=
    Scheme.Pullback.exists_preimage_pullback (f := f) (g := j) x v hv.symm
  have _ : IsNormal (pullback f j) := isNormal_of_isOpenImmersion (pullback.fst f j)
  have _ : IsLocallyNoetherian (pullback f j) :=
    LocallyOfFiniteType.isLocallyNoetherian (pullback.fst f j)
  obtain ⟨Z, _, _, k, _, _, z, hkz⟩ := exists_isIntegral_isNormal_isClosedImmersion
    (pullback f j) xV
  set d : Z ⟶ V := k ≫ pullback.snd f j with hd
  have _ : IsIntegralHom d := inferInstance
  have _ : IsAffine (Z) := isAffine_of_isAffineHom d
  have hc : d ≫ j = (k ≫ pullback.fst f j) ≫ f := by
    simp only [hd, Category.assoc, pullback.condition]
  have _ : IsDominant d := isDominant_of_comp_injective d j j.isOpenEmbedding.injective (by
    rw [hc, Scheme.Hom.comp_apply]
    refine hgen _ (mem_genericPoints_of_generalizingMap
      (k ≫ pullback.fst f j).isOpenEmbedding.generalizingMap ?_)
    simp [genericPoints_eq_singleton])
  have hdz : d.base z = v := by
    rw [hd, Scheme.Hom.comp_apply, hkz]
    exact hxVv
  obtain ⟨z', hz'z, hdz'⟩ := generalizingMap_base_of_isIntegralHom_affine d
    (show w ⤳ d.base z by rw [hdz]; exact hwv)
  refine ⟨(pullback.fst f j).base (k.base z'), ?_, ?_⟩
  · have h := hz'z.map (k ≫ pullback.fst f j).continuous
    change (pullback.fst f j).base (k.base z') ⤳ (pullback.fst f j).base (k.base z) at h
    rwa [hkz, hxV] at h
  · exact (congr($(hc).base z')).symm.trans ((congrArg j.base hdz').trans hw)

end AlgebraicGeometry

end
