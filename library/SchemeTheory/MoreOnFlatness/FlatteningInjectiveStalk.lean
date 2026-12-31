/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningInjectiveStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Images
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.UniversallyExact
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.AssociatedPoints.Mono
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.PullbackOpen
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FlatPullbackStalk
public import SchemeTheory.MorphismsOfSchemes.AffineQcohPushforward.Basic

/-!
# Injectivity on stalks

Let $g : X' → X$ be a flat morphism of schemes and let $F$ be an $\mathcal O_X$-module. The map
$F → g_* g^* F$ is injective on the stalks at the points of the image of $g$. A map from a
quasi-coherent module is a monomorphism if it is injective on the stalks at the weakly associated
points of the source.

## Main results

* `AlgebraicGeometry.stalk_pullbackPushforwardUnit_injective_of_flat`
* `AlgebraicGeometry.mono_of_stalk_injective_on_weaklyAssociatedPoints_of_source_quasicoherent`

## References

* [Stacks Project, Tag 05AN](https://stacks.math.columbia.edu/tag/05AN)
* [Stacks Project, Tag 05AP](https://stacks.math.columbia.edu/tag/05AP)
* [Stacks Project, Tag 05CK](https://stacks.math.columbia.edu/tag/05CK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- Let `g : X' ⟶ X` be a flat morphism and let `F` be an `𝒪_X`-module. The map `F ⟶ g_* g^* F` is
injective on the stalk at `g x'`. -/
theorem stalk_pullbackPushforwardUnit_injective_of_flat
    {X' X : Scheme.{u}} (g : X' ⟶ X) [Flat g] (F : X.Modules) (x' : X') :
    Function.Injective
      (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (g x')).map
        ((Scheme.Modules.toPresheaf X).map
          ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F))).hom) := by
  let P := (Scheme.Modules.pullback g).obj F
  let b := (g.toLRSHom.toShHom).hom.base x'
  let R := X.presheaf.stalk b
  let S := X'.presheaf.stalk x'
  let M := TopCat.Presheaf.stalk (C := AddCommGrpCat.{u}) F.val.presheaf b
  let φ := ((g.toLRSHom.toShHom).hom.stalkMap x').hom
  let : Algebra R S := φ.toAlgebra
  let : Module R M :=
    PresheafOfModules.instModuleCarrierStalkCommRingCatCarrierAbPresheafOpensCarrier
      (R := X.presheaf) F.val b
  have hφ : φ.FaithfullyFlat := Flat.faithfullyFlat_stalkMap g x'
  obtain ⟨e, he⟩ := RingedSpaceModuleAdjunction.exists_modulePullbackStalkLinearEquiv
    g.toLRSHom.toShHom F x'
  let ψ := TopCat.Presheaf.stalkPushforward AddCommGrpCat.{u} g.base P.val.presheaf x'
  refine Function.Injective.of_comp (f := fun z ↦ e (ψ.hom z)) ?_
  suffices h : ∀ a : M, e (ψ.hom (((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} b).map
      ((Scheme.Modules.toPresheaf X).map
        ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F))).hom a)) =
        TensorProduct.mk R S M 1 a from
    fun a₁ a₂ h₁₂ ↦ faithfullyFlat_tensor_mk_injective φ hφ M
      ((h a₁).symm.trans (Eq.trans h₁₂ (h a₂)))
  intro a
  obtain ⟨U, hxU, s, rfl⟩ := TopCat.Presheaf.exists_germ_eq F.presheaf a
  have hunit := TopCat.Presheaf.stalkFunctor_map_germ_apply (C := AddCommGrpCat.{u}) U (g x') hxU
    ((Scheme.Modules.toPresheaf X).map
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F)) s
  have hpush := congrArg (fun k ↦ k.hom
    ((((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app F).app U) s))
    (TopCat.Presheaf.stalkPushforward_germ (C := AddCommGrpCat.{u}) g.base P.presheaf U x' hxU)
  exact (congrArg (fun z ↦ e (ψ.hom z)) hunit).trans ((congrArg e hpush).trans (he U hxU s))

/-- Let `F ⟶ G` be a map that is injective on the stalks at the weakly associated points of `F`. A
submodule of `F` that maps to zero has no weakly associated points. -/
private theorem weaklyAssociatedPoints_eq_empty_of_comp_eq_zero {X : Scheme.{u}}
    {I F G : X.Modules} (ι : I ⟶ F) [Mono ι] (q : F ⟶ G) (hιq : ι ≫ q = 0)
    (hinj : ∀ x : X, x ∈ DCAG.Divisors.weaklyAssociatedPoints F →
      Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf X).map q)).hom) :
    DCAG.Divisors.weaklyAssociatedPoints I = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun x hx ↦ ?_
  let St := TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x
  let Q := Scheme.Modules.toPresheaf X
  have hz : St.map (Q.map ι) ≫ St.map (Q.map q) = 0 := by
    rw [← St.map_comp, ← Q.map_comp, hιq]
    simp
  have hι (a : St.obj I.val.presheaf) : (St.map (Q.map ι)).hom a = 0 :=
    hinj x (weaklyAssociatedPoints_subset_of_mono ι hx)
      ((congrArg (fun k ↦ k.hom a) hz).trans (map_zero _).symm)
  have : Subsingleton (St.obj I.val.presheaf) :=
    ⟨fun a b ↦ stalk_map_injective_of_mono ι x ((hι a).trans (hι b).symm)⟩
  exact not_nontrivial_iff_subsingleton.mpr this
    (DCAG.Divisors.IsWeaklyAssociatedPoint.nontrivial hx)

/-- Let `X` be affine and let `q : F ⟶ G` be a map from a quasi-coherent module that is injective on
the stalks at the weakly associated points of `F`. A map from a quasi-coherent module to `F` whose
composite with `q` is zero is zero. -/
theorem image_eq_zero_of_stalk_injective_on_weaklyAssociatedPoints
    {X : Scheme.{u}} [IsAffine X] {A F G : X.Modules}
    [A.IsQuasicoherent] [F.IsQuasicoherent]
    (i : A ⟶ F) (q : F ⟶ G)
    (hiq : i ≫ q = 0)
    (hinj : ∀ x : X, x ∈ DCAG.Divisors.weaklyAssociatedPoints F →
      Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf X).map q)).hom) :
    i = 0 := by
  let ι : Abelian.image i ⟶ F := Abelian.image.ι i
  have hιq : ι ≫ q = 0 := by
    rw [← cancel_epi (Abelian.factorThruImage i), ← Category.assoc, Abelian.image.fac i, hiq,
      comp_zero]
  have hι : ι = 0 := ((isZero_iff_weaklyAssociatedPoints_eq_empty _).2
    (weaklyAssociatedPoints_eq_empty_of_comp_eq_zero ι q hιq hinj)).eq_of_src _ _
  rw [← Abelian.image.fac i, show Abelian.image.ι i = 0 from hι, comp_zero]

/-- Let `X` be affine. A map from a quasi-coherent module `F` that is injective on the stalks at the
weakly associated points of `F` is injective on global sections. -/
theorem appTop_injective_of_stalk_injective_on_weaklyAssociatedPoints
    {X : Scheme.{u}} [IsAffine X] {F G : X.Modules} [F.IsQuasicoherent]
    (q : F ⟶ G)
    (hinj : ∀ x : X, x ∈ DCAG.Divisors.weaklyAssociatedPoints F →
      Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf X).map q)).hom) :
    Function.Injective (q.app ⊤).hom := by
  refine (injective_iff_map_eq_zero (q.app ⊤).hom).mpr fun s hs => ?_
  let t : F.sections := F.val.sectionsMk
    (fun U ↦ F.val.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op s)
    (fun U V k ↦ by
      refine Eq.trans (PresheafOfModules.map_comp_apply F.val
        (homOfLE (show U.unop ≤ ⊤ from le_top)).op k s).symm ?_
      congr 1)
  let i : structureSheafModule X ⟶ F := F.unitHomEquiv.symm t
  have hit : F.unitHomEquiv i = t := F.unitHomEquiv.apply_symm_apply t
  have hiq : i ≫ q = 0 := by
    apply G.unitHomEquiv.injective
    apply PresheafOfModules.sections_ext
    intro U
    change q.val.app U ((F.unitHomEquiv i).val U) = 0
    rw [hit]
    exact (q.app_presheaf_map (homOfLE le_top) s).trans (by rw [hs]; exact map_zero _)
  have he := congrArg (fun a ↦ (F.unitHomEquiv a).val (Opposite.op ⊤))
    (image_eq_zero_of_stalk_injective_on_weaklyAssociatedPoints i q hiq hinj)
  change (F.unitHomEquiv i).val (Opposite.op ⊤) = 0 at he
  rw [hit] at he
  change F.presheaf.map (𝟙 (Opposite.op ⊤)) s = 0 at he
  simpa using he

/-- If a map of modules is injective on the stalk at `j x`, then its restriction along the open
immersion `j` is injective on the stalk at `x`. -/
theorem stalk_injective_restrict {X Y : Scheme.{u}} (j : X ⟶ Y)
    [IsOpenImmersion j] {F G : Y.Modules} (q : F ⟶ G) (x : X)
    (hq : Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} (j x)).map
      ((Scheme.Modules.toPresheaf Y).map q)).hom) :
    Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
      ((Scheme.Modules.toPresheaf X).map ((Scheme.Modules.restrictFunctor j).map q))).hom := by
  let e := Scheme.Modules.restrictStalkNatIso j x
  intro a b hab
  apply (ConcreteCategory.bijective_of_isIso (e.hom.app F)).1
  apply hq
  have hn' (a) := ConcreteCategory.congr_hom (e.hom.naturality q) a
  exact (hn' a).symm.trans ((congrArg (e.hom.app G).hom hab).trans (hn' b))

/-- A map from a quasi-coherent module `F` that is injective on the stalks at the weakly associated
points of `F` is a monomorphism. -/
theorem mono_of_stalk_injective_on_weaklyAssociatedPoints_of_source_quasicoherent
    {X : Scheme.{u}} {F G : X.Modules} [F.IsQuasicoherent]
    (q : F ⟶ G)
    (hinj : ∀ x : X, x ∈ DCAG.Divisors.weaklyAssociatedPoints F →
      Function.Injective ((TopCat.Presheaf.stalkFunctor AddCommGrpCat.{u} x).map
        ((Scheme.Modules.toPresheaf X).map q)).hom) :
    Mono q := by
  have happ (U : X.Opens) : Function.Injective (q.app U).hom := by
    apply (injective_iff_map_eq_zero (q.app U).hom).mpr
    intro s hs
    apply TopCat.Presheaf.section_ext ⟨F.presheaf, F.isSheaf⟩ U s 0
    intro x hx
    obtain ⟨V, hV, hxV, hVU⟩ := Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens hx
    let j := Scheme.Opens.ι (X := X) V
    let qV := (Scheme.Modules.restrictFunctor j).map q
    have : IsAffine (Scheme.Opens.toScheme (X := X) V) := hV
    have hinjV : Function.Injective (qV.app ⊤).hom :=
      appTop_injective_of_stalk_injective_on_weaklyAssociatedPoints qV (fun y hy ↦
        stalk_injective_restrict j q y (hinj (j y)
          ((isWeaklyAssociatedPoint_restrict_iff j F y).mp hy)))
    have hImage : j ''ᵁ (⊤ : (Scheme.Opens.toScheme (X := X) V).Opens) = V := by simp [j]
    have hqV : Function.Injective (q.app (j ''ᵁ ⊤)).hom := hinjV
    rw [hImage] at hqV
    have hzero : F.presheaf.map (homOfLE hVU).op s = 0 := by
      apply hqV
      rw [q.app_presheaf_map (homOfLE hVU) s, hs, map_zero, map_zero]
    rw [← F.presheaf.germ_res_apply (homOfLE hVU) x hxV s, hzero, map_zero, map_zero]
  exact (Scheme.Modules.toPresheaf X).mono_of_mono_map
    ((NatTrans.mono_iff_mono_app _).mpr fun U ↦ ConcreteCategory.mono_of_injective _ (happ U.unop))

end AlgebraicGeometry

end
