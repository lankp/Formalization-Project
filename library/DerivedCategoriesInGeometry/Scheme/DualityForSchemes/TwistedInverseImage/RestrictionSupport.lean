/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/RestrictionSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CompactPerfect
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.OpenBaseChange

/-!
# The twisted inverse image, restriction to opens, and supports

Let `f : X ⟶ Y` be a morphism of quasi-compact and quasi-separated schemes, `j : V ⟶ Y` a
quasi-compact open immersion with base change `j' : U ⟶ X`, and `a`, `a'` the right adjoints of
`Rf_*` and `Rf'_*` on `D_QCoh`.  The restriction map `(j')^* ∘ a ⟶ a' ∘ j^*` ([Stacks, Tag 0A9L]) is
invertible on `D⁺_QCoh(𝒪_Y)` if and only if `a(Q)|_U = 0` for every `Q ∈ D⁺_QCoh(𝒪_Y)` with
`Q|_V = 0`, and likewise on `D_QCoh(𝒪_Y)` ([Stacks, Tag 0A9N]).

## Main results

* `DCAG.Duality.isIso_twistedInverseImageRestrictionMap_app_iff`: the map is invertible at `K` if
  and only if `(j')^*a(K) ⟶ (j')^*a(Rj_* j^*K)` is.
* `DCAG.Duality.isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap_of_isBoundedBelow`,
  `DCAG.Duality.isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap`: these two
  equivalences, for any cartesian square along an open immersion.
* `DCAG.Duality.isZero_restrict_twistedInverseImage_of_isBoundedBelow`: if `a` commutes with direct
  sums and the compact objects of `D_QCoh(𝒪_Y)` are bounded below, the condition for bounded below
  `Q` implies that for all `Q`.
* `DCAG.Duality.isIso_twistedInverseImageRestrictionMap_iff`: the three statements for an open
  immersion with quasi-compact source.

## Implementation notes

"Supported on `Y ∖ V`" is stated as "restricts to zero on `V`".

## References

* [Stacks Project, Tag 0A9L](https://stacks.math.columbia.edu/tag/0A9L)
* [Stacks Project, Tag 0A9N](https://stacks.math.columbia.edu/tag/0A9N)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  CategoryTheory.Pretriangulated

universe u

namespace DCAG.Duality

open OpenImmersion

/-- The twisted inverse image commutes with the shift so that it is a triangulated functor. -/
private theorem exists_commShift_isTriangulated_twistedInverseImage {X Y : Scheme.{u}}
    (f : X ⟶ Y) (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    [(quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint] :
    ∃ _ : (twistedInverseImage f hpushf).CommShift ℤ,
      (twistedInverseImage f hpushf).IsTriangulated := by
  let adj := twistedInverseImageAdjunction f hpushf
  let := adj.rightAdjointCommShift ℤ
  let := adj.commShift_of_leftAdjoint ℤ
  exact ⟨‹_›, adj.isTriangulated_rightAdjoint⟩

section Pointwise

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j'] [IsOpenImmersion j]
  (hpushj' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor X.Modules i).obj
      ((derivedPushforward j').obj K.obj)).IsQuasicoherent)
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (hpushf' : ∀ (K : quasiCoherentDerivedCategory U) (i : ℤ),
    ((DerivedCategory.homologyFunctor V.Modules i).obj
      ((derivedPushforward f').obj K.obj)).IsQuasicoherent)
  (hpushj : ∀ (K : quasiCoherentDerivedCategory V) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward j).obj K.obj)).IsQuasicoherent)
  [(quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]
  [(quasiCoherentDerivedPushforward f' hpushf').IsLeftAdjoint]
  (sq : IsPullback j' f' f j)

/-- The restriction map `(j')^*a(K) ⟶ a'(j^*K)` is invertible if and only if
`(j')^*a(K) ⟶ (j')^*a(Rj_* j^*K)`, the image of the unit of `j^* ⊣ Rj_*`, is. -/
theorem isIso_twistedInverseImageRestrictionMap_app_iff (K : quasiCoherentDerivedCategory Y) :
    IsIso ((twistedInverseImageRestrictionMap j' f' f j hpushj' hpushf hpushf' hpushj
      (isQuasicoherent_homology_derivedRestrict j) (isQuasicoherent_homology_derivedRestrict j')
      sq).app K) ↔
    IsIso ((quasiCoherentDerivedRestrict j' (isQuasicoherent_homology_derivedRestrict j')).map
      ((twistedInverseImage f hpushf).map
        ((quasiCoherentDerivedRestrictAdjunction j (isQuasicoherent_homology_derivedRestrict j)
          hpushj).unit.app K))) := by
  have : IsIso (quasiCoherentDerivedRestrictAdjunction j'
      (isQuasicoherent_homology_derivedRestrict j') hpushj').counit :=
    isIso_liftDerivedRestrictPushforwardAdjunction_counit j' _ _ _ _
  simp only [twistedInverseImageRestrictionMap, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app,
    Functor.associator_hom_app, Functor.associator_inv_app, Functor.leftUnitor_inv_app,
    Functor.rightUnitor_hom_app, Functor.comp_obj, Functor.id_obj,
    Category.id_comp, Category.comp_id]
  exact isIso_comp_right_iff _ _

/-- The restriction to `V` of the unit `K ⟶ Rj_* j^*K` is invertible. -/
theorem isIso_derivedRestrict_map_unit_app (K : DerivedCategory Y.Modules) :
    IsIso ((derivedRestrict j).map ((derivedRestrictPushforwardAdjunction j).unit.app K)) := by
  rw [IsIso.eq_inv_of_inv_hom_id
    ((derivedRestrictPushforwardAdjunction j).left_triangle_components K)]
  infer_instance

/-- Restriction along an open immersion preserves lower bounds of cohomology. -/
theorem isGE_derivedRestrict_obj (K : DerivedCategory Y.Modules) (n : ℤ) [K.IsGE n] :
    ((derivedRestrict j).obj K).IsGE n :=
  (DerivedCategory.isGE_iff _ _).2 fun i hi ↦
    ((Scheme.Modules.restrictFunctor j).map_isZero (K.isZero_of_isGE n i hi)).of_iso
    (((Scheme.Modules.restrictFunctor j).mapDerivedCategoryHomologyIso i).app K)

/-- Derived direct image preserves lower bounds of cohomology. -/
theorem isGE_derivedPushforward_obj_of_isGE {X Y : Scheme.{u}} (g : X ⟶ Y)
    (K : DerivedCategory X.Modules) (n : ℤ) [K.IsGE n] :
    ((derivedPushforward g).obj K).IsGE n :=
  DCAG.SmallDerivedCategory.isGE_obj_of_isGE (Scheme.Modules.pushforward g)
    (derivedPushforward g) (derivedPushforwardUnit g)
    (fun I hI ↦ isIso_derivedPushforwardUnit_app_of_isKInjective g I hI) K n inferInstance

section Cone

variable {K Q : quasiCoherentDerivedCategory Y}
  {g : (quasiCoherentDerivedRestrict j (isQuasicoherent_homology_derivedRestrict j) ⋙
    quasiCoherentDerivedPushforward j hpushj).obj K ⟶ Q} {h : Q ⟶ K⟦(1 : ℤ)⟧}

/-- A cone of the unit `K ⟶ Rj_* j^*K` restricts to zero on `V`. -/
private theorem isZero_derivedRestrict_cone_unit
    (hT : Triangle.mk ((quasiCoherentDerivedRestrictAdjunction j
      (isQuasicoherent_homology_derivedRestrict j) hpushj).unit.app K) g h ∈ distTriang _) :
    IsZero ((derivedRestrict j).obj Q.obj) := by
  have hT₂ := (derivedRestrict j).map_distinguished _ ((ObjectProperty.ι _).map_distinguished _ hT)
  refine (Triangle.isZero₃_iff_isIso₁ _ hT₂).2 ?_
  have hu := isIso_derivedRestrict_map_unit_app j K.obj
  rw [← map_liftDerivedRestrictPushforwardAdjunction_unit_app j _ _
    (isQuasicoherent_homology_derivedRestrict j) hpushj K] at hu
  exact hu

/-- If `K` is in degrees `≥ n`, then a cone of the unit `K ⟶ Rj_* j^*K` is in degrees `≥ n - 1`. -/
private theorem isGE_cone_unit
    (hT : Triangle.mk ((quasiCoherentDerivedRestrictAdjunction j
      (isQuasicoherent_homology_derivedRestrict j) hpushj).unit.app K) g h ∈ distTriang _)
    (n : ℤ) (hn : K.obj.IsGE n) : Q.obj.IsGE (n - 1) := by
  have : DerivedCategory.TStructure.t.IsGE K.obj n := hn
  have := isGE_derivedRestrict_obj j K.obj n
  have h₂ : DerivedCategory.TStructure.t.IsGE
      ((derivedPushforward j).obj ((derivedRestrict j).obj K.obj)) n :=
    isGE_derivedPushforward_obj_of_isGE j _ n
  have h₂' : DerivedCategory.TStructure.t.IsGE
      ((derivedPushforward j).obj ((derivedRestrict j).obj K.obj)) (n - 1) :=
    DerivedCategory.TStructure.t.isGE_of_ge _ (n - 1) n
  have h₃ : DerivedCategory.TStructure.t.IsGE (K.obj⟦(1 : ℤ)⟧) (n - 1) :=
    DerivedCategory.TStructure.t.isGE_shift K.obj n 1 (n - 1)
  exact DerivedCategory.TStructure.t.isGE₂ _
    (rot_of_distTriang _ ((ObjectProperty.ι _).map_distinguished _ hT)) (n - 1) h₂' h₃

end Cone

/-- **The cone of the unit.** For `K ∈ D_QCoh(𝒪_Y)`, the unit `K ⟶ Rj_* j^*K` has a cone `Q` that
restricts to zero on `V`, is in degrees `≥ n - 1` if `K` is in degrees `≥ n`, and for which
`a(Q)|_U = 0` implies that the restriction map `(j')^*a(K) ⟶ a'(j^*K)` is invertible. -/
theorem exists_cone_unit (K : quasiCoherentDerivedCategory Y) :
    ∃ Q : quasiCoherentDerivedCategory Y,
      IsZero ((derivedRestrict j).obj Q.obj) ∧
      (∀ n : ℤ, K.obj.IsGE n → Q.obj.IsGE (n - 1)) ∧
      (IsZero ((derivedRestrict j').obj ((twistedInverseImage f hpushf).obj Q).obj) →
        IsIso ((twistedInverseImageRestrictionMap j' f' f j hpushj' hpushf hpushf' hpushj
          (isQuasicoherent_homology_derivedRestrict j)
          (isQuasicoherent_homology_derivedRestrict j') sq).app K)) := by
  let adjL := quasiCoherentDerivedRestrictAdjunction j
    (isQuasicoherent_homology_derivedRestrict j) hpushj
  obtain ⟨Q, g, h, hT⟩ := distinguished_cocone_triangle (adjL.unit.app K)
  refine ⟨Q, isZero_derivedRestrict_cone_unit j hpushj hT, isGE_cone_unit j hpushj hT,
    fun hQ ↦ ?_⟩
  rw [isIso_twistedInverseImageRestrictionMap_app_iff]
  obtain ⟨_, _⟩ := exists_commShift_isTriangulated_twistedInverseImage f hpushf
  have hT' := (derivedRestrict j').map_distinguished _
    ((ObjectProperty.ι _).map_distinguished _
      ((twistedInverseImage f hpushf).map_distinguished _ hT))
  have : IsIso ((ObjectProperty.ι _).map
      ((quasiCoherentDerivedRestrict j' (isQuasicoherent_homology_derivedRestrict j')).map
        ((twistedInverseImage f hpushf).map (adjL.unit.app K)))) :=
    (Triangle.isZero₃_iff_isIso₁ _ hT').1 hQ
  exact isIso_of_reflects_iso _ (ObjectProperty.ι _)

/-- If `Q|_V = 0` and the restriction map `(j')^*a(Q) ⟶ a'(j^*Q)` is invertible, then `a(Q)|_U = 0`.
-/
theorem isZero_of_isIso_twistedInverseImageRestrictionMap_app (Q : quasiCoherentDerivedCategory Y)
    (hQ : IsZero ((derivedRestrict j).obj Q.obj))
    (h : IsIso ((twistedInverseImageRestrictionMap j' f' f j hpushj' hpushf hpushf' hpushj
      (isQuasicoherent_homology_derivedRestrict j)
      (isQuasicoherent_homology_derivedRestrict j') sq).app Q)) :
    IsZero ((derivedRestrict j').obj ((twistedInverseImage f hpushf).obj Q).obj) := by
  rw [isIso_twistedInverseImageRestrictionMap_app_iff] at h
  let adjL := quasiCoherentDerivedRestrictAdjunction j
    (isQuasicoherent_homology_derivedRestrict j) hpushj
  let adjL' := quasiCoherentDerivedRestrictAdjunction j'
    (isQuasicoherent_homology_derivedRestrict j') hpushj'
  have := adjL.isRightAdjoint
  have := adjL'.isLeftAdjoint
  have := (twistedInverseImageAdjunction f hpushf).isRightAdjoint
  have h₁ : IsZero ((quasiCoherentDerivedRestrict j
      (isQuasicoherent_homology_derivedRestrict j)).obj Q) :=
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ hQ
  have h₂ := (quasiCoherentDerivedRestrict j'
    (isQuasicoherent_homology_derivedRestrict j')).map_isZero
      ((twistedInverseImage f hpushf).map_isZero
        ((quasiCoherentDerivedPushforward j hpushj).map_isZero h₁))
  exact (ObjectProperty.ι _).map_isZero (h₂.of_iso (asIso
    ((quasiCoherentDerivedRestrict j' (isQuasicoherent_homology_derivedRestrict j')).map
      ((twistedInverseImage f hpushf).map (adjL.unit.app Q)))))

/-- **Restriction of the twisted inverse image and supports, for bounded below objects**
([Stacks, Tag 0A9N], part (1)). One has `a(Q)|_U = 0` for all `Q ∈ D⁺_QCoh(𝒪_Y)` with `Q|_V = 0` if
and only if the map `(j')^* ∘ a ⟶ a' ∘ j^*` is invertible on `D⁺_QCoh(𝒪_Y)`.
-/
theorem isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap_of_isBoundedBelow :
    (∀ Q : quasiCoherentDerivedCategory Y, DerivedCategoryB.IsBoundedBelow Q.obj →
      IsZero ((derivedRestrict j).obj Q.obj) →
        IsZero ((derivedRestrict j').obj ((twistedInverseImage f hpushf).obj Q).obj)) ↔
    ∀ K : quasiCoherentDerivedCategory Y, DerivedCategoryB.IsBoundedBelow K.obj →
      IsIso ((twistedInverseImageRestrictionMap j' f' f j hpushj' hpushf hpushf' hpushj
        (isQuasicoherent_homology_derivedRestrict j)
        (isQuasicoherent_homology_derivedRestrict j') sq).app K) := by
  refine ⟨fun h K ⟨n, hn⟩ ↦ ?_, fun h Q hQb hQ ↦
    isZero_of_isIso_twistedInverseImageRestrictionMap_app j' f' f j hpushj' hpushf hpushf'
      hpushj sq Q hQ (h Q hQb)⟩
  have hGE : K.obj.IsGE n := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hn i hi
  obtain ⟨Q, hQ, hQb, hiso⟩ := exists_cone_unit j' f' f j hpushj' hpushf hpushf' hpushj sq K
  have := hQb n hGE
  exact hiso (h Q ⟨n - 1, fun i hi ↦ DerivedCategory.isZero_of_isGE _ (n - 1) i hi⟩ hQ)

/-- **Restriction of the twisted inverse image and supports** ([Stacks, Tag 0A9N], part (2)). One
has `a(Q)|_U = 0` for all `Q ∈ D_QCoh(𝒪_Y)` with `Q|_V = 0` if and only if the map
`(j')^* ∘ a ⟶ a' ∘ j^*` is invertible on `D_QCoh(𝒪_Y)`. -/
theorem isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap :
    (∀ Q : quasiCoherentDerivedCategory Y, IsZero ((derivedRestrict j).obj Q.obj) →
        IsZero ((derivedRestrict j').obj ((twistedInverseImage f hpushf).obj Q).obj)) ↔
    ∀ K : quasiCoherentDerivedCategory Y,
      IsIso ((twistedInverseImageRestrictionMap j' f' f j hpushj' hpushf hpushf' hpushj
        (isQuasicoherent_homology_derivedRestrict j)
        (isQuasicoherent_homology_derivedRestrict j') sq).app K) := by
  refine ⟨fun h K ↦ ?_, fun h Q hQ ↦
    isZero_of_isIso_twistedInverseImageRestrictionMap_app j' f' f j hpushj' hpushf hpushf'
      hpushj sq Q hQ (h Q)⟩
  obtain ⟨Q, hQ, -, hiso⟩ := exists_cone_unit j' f' f j hpushj' hpushf hpushf' hpushj sq K
  exact hiso (h Q hQ)

end Pointwise

/-! ### Part (3): direct sums -/

section Sums

/-- The objects that a functor preserving direct sums maps to zero are closed under direct sums. -/
theorem _root_.CategoryTheory.Pretriangulated.isClosedUnderColimitsOfShape_kerProp
    {C D : Type*} [Category C] [Category D] [HasZeroMorphisms D] (G : C ⥤ D) (J : Type*)
    [PreservesColimitsOfShape (Discrete J) G] :
    (CategoryTheory.Pretriangulated.kerProp G).IsClosedUnderColimitsOfShape (Discrete J) where
  colimitsOfShape_le := by
    rintro X ⟨h⟩
    change IsZero (G.obj X)
    rw [IsZero.iff_id_eq_zero]
    refine (isColimitOfPreserves G h.isColimit).hom_ext fun k ↦ ?_
    have hk : IsZero (G.obj (h.diag.obj k)) := h.prop_diag_obj k
    exact hk.eq_of_src _ _

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j'] [IsOpenImmersion j]
  [CompactSpace X] [CompactSpace Y] [QuasiSeparatedSpace Y]
  [AlgebraicGeometry.QuasiCompact j'] [AlgebraicGeometry.QuasiCompact j]
  (hpushf : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  [(quasiCoherentDerivedPushforward f hpushf).IsLeftAdjoint]

/-- **The condition on supports passes from bounded below to all objects** ([Stacks, Tag 0A9N], part
(3)).  Let the compact objects of `D_QCoh(𝒪_Y)` be bounded below, and let `a` commute with direct
sums.  If `a(Q)|_U = 0` for all `Q ∈ D⁺_QCoh(𝒪_Y)` with `Q|_V = 0`, then also for all
`Q ∈ D_QCoh(𝒪_Y)` with `Q|_V = 0`. -/
theorem isZero_restrict_twistedInverseImage_of_isBoundedBelow
    [∀ α : Type u, PreservesColimitsOfShape (Discrete α) (twistedInverseImage f hpushf)]
    (hbdd : ∀ K : quasiCoherentDerivedCategory Y, IsCompactObject.{u} K →
      DerivedCategoryB.IsBoundedBelow K.obj)
    (h : ∀ Q : quasiCoherentDerivedCategory Y, DerivedCategoryB.IsBoundedBelow Q.obj →
      IsZero ((derivedRestrict j).obj Q.obj) →
        IsZero ((derivedRestrict j').obj ((twistedInverseImage f hpushf).obj Q).obj))
    (Q : quasiCoherentDerivedCategory Y) (hQ : IsZero ((derivedRestrict j).obj Q.obj)) :
    IsZero ((derivedRestrict j').obj ((twistedInverseImage f hpushf).obj Q).obj) := by
  obtain ⟨ι, K, hKc, hK0, hKdet⟩ := SupportedGeneration.kernelDetected j
  let adjj := restrictedDerivedRestrictAdjunction j
  let adjj' := restrictedDerivedRestrictAdjunction j'
  obtain ⟨_, _⟩ := exists_commShift_isTriangulated_twistedInverseImage f hpushf
  have := adjj'.leftAdjoint_preservesColimits
  let G := twistedInverseImage f hpushf ⋙ restrictedDerivedRestrict j'
  obtain ⟨h₁, h₂, h₃⟩ := CategoryTheory.Pretriangulated.kerProp_isTriangulated (L := G)
  have := h₁
  have := h₂
  have := h₃
  have : ∀ J : Type u, (CategoryTheory.Pretriangulated.kerProp G).IsClosedUnderColimitsOfShape
      (Discrete J) := fun J ↦ isClosedUnderColimitsOfShape_kerProp G J
  have hQ' : IsZero ((restrictedDerivedRestrict j).obj Q) :=
    IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _ hQ
  have hloc := CategoryTheory.Pretriangulated.localizingClosure_of_isZero adjj K hKc hK0 hKdet hQ'
  have hle : (ofObj K).localizingClosure.{u} ≤ CategoryTheory.Pretriangulated.kerProp G := by
    refine ObjectProperty.localizingClosure_le ?_
    rintro _ ⟨i⟩
    exact IsZero.of_full_of_faithful_of_isZero (ObjectProperty.ι _) _
      (h (K i) (hbdd _ (hKc i)) ((ObjectProperty.ι _).map_isZero (hK0 i)))
  exact (ObjectProperty.ι _).map_isZero (hle _ hloc)

end Sums

/-! ### The statement for quasi-compact quasi-separated schemes -/

section Qcqs

/-- In a cartesian square with `f` quasi-compact and `V` quasi-compact, `U` is quasi-compact. -/
theorem compactSpace_of_isPullback {U X V Y : Scheme.{u}} {j' : U ⟶ X} {f' : U ⟶ V} {f : X ⟶ Y}
    {j : V ⟶ Y} (sq : IsPullback j' f' f j) [AlgebraicGeometry.QuasiCompact f] [CompactSpace V] :
    CompactSpace U :=
  have : AlgebraicGeometry.QuasiCompact f' := MorphismProperty.of_isPullback sq inferInstance
  QuasiCompact.compactSpace_of_compactSpace f'

variable {U X V Y : Scheme.{u}} (j' : U ⟶ X) (f' : U ⟶ V) (f : X ⟶ Y) (j : V ⟶ Y)
  [IsOpenImmersion j] [CompactSpace X] [QuasiSeparatedSpace X] [CompactSpace Y]
  [QuasiSeparatedSpace Y] [CompactSpace V]

/-- **Restriction of the twisted inverse image to opens and supports** ([Stacks, Tag 0A9N]).  Let
`f : X ⟶ Y` be a morphism of quasi-compact and quasi-separated schemes, `a` the right adjoint of
`Rf_*` on `D_QCoh`, `j : V ⟶ Y` an open immersion with `V` quasi-compact and `j' : U ⟶ X` its base
change.  Let `φ : (j')^* ∘ a ⟶ a' ∘ j^*` be the restriction map
`DCAG.Duality.OpenImmersion.twistedInverseImageRestrictionMap`.

1. `a(Q)|_U = 0` for all `Q ∈ D⁺_QCoh(𝒪_Y)` with `Q|_V = 0` if and only if `φ` is invertible on
   `D⁺_QCoh(𝒪_Y)`.
2. The same holds with `D_QCoh(𝒪_Y)` in place of `D⁺_QCoh(𝒪_Y)`.
3. If `a` commutes with direct sums and `φ` is invertible on `D⁺_QCoh(𝒪_Y)`, then it is invertible
   on `D_QCoh(𝒪_Y)`. -/
@[stacks 0A9N]
theorem isIso_twistedInverseImageRestrictionMap_iff (sq : IsPullback j' f' f j) :
    haveI : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
    haveI : QuasiSeparatedSpace V := j.isOpenEmbedding.quasiSeparatedSpace
    haveI : QuasiSeparatedSpace U := j'.isOpenEmbedding.quasiSeparatedSpace
    haveI : CompactSpace U := compactSpace_of_isPullback sq
    let a := twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
    let φ := twistedInverseImageRestrictionMap j' f' f j
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f')
      (isQuasicoherent_homology_derivedPushforward_of_qcqs j)
      (isQuasicoherent_homology_derivedRestrict j) (isQuasicoherent_homology_derivedRestrict j') sq
    ((∀ Q : quasiCoherentDerivedCategory Y, DerivedCategoryB.IsBoundedBelow Q.obj →
        IsZero ((derivedRestrict j).obj Q.obj) → IsZero ((derivedRestrict j').obj (a.obj Q).obj)) ↔
      ∀ K : quasiCoherentDerivedCategory Y, DerivedCategoryB.IsBoundedBelow K.obj →
        IsIso (φ.app K)) ∧
    ((∀ Q : quasiCoherentDerivedCategory Y,
        IsZero ((derivedRestrict j).obj Q.obj) → IsZero ((derivedRestrict j').obj (a.obj Q).obj)) ↔
      ∀ K : quasiCoherentDerivedCategory Y, IsIso (φ.app K)) ∧
    ((∀ α : Type u, PreservesColimitsOfShape (Discrete α) a) →
      (∀ K : quasiCoherentDerivedCategory Y, DerivedCategoryB.IsBoundedBelow K.obj →
        IsIso (φ.app K)) → ∀ K : quasiCoherentDerivedCategory Y, IsIso (φ.app K)) := by
  have : IsOpenImmersion j' := MorphismProperty.of_isPullback sq.flip inferInstance
  have : QuasiSeparatedSpace V := j.isOpenEmbedding.quasiSeparatedSpace
  have : QuasiSeparatedSpace U := j'.isOpenEmbedding.quasiSeparatedSpace
  have : CompactSpace U := compactSpace_of_isPullback sq
  refine ⟨isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap_of_isBoundedBelow
    j' f' f j _ _ _ _ sq, ?_, ?_⟩
  · exact isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap j' f' f j _ _ _ _ sq
  · intro _ h K
    refine (isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap j' f' f j _ _ _ _
      sq).1 (fun Q hQ ↦ isZero_restrict_twistedInverseImage_of_isBoundedBelow j' f j _
      isBoundedBelow_of_isCompactObject ?_ Q hQ) K
    exact (isZero_restrict_twistedInverseImage_iff_isIso_restrictionMap_of_isBoundedBelow
      j' f' f j _ _ _ _ sq).2 h

end Qcqs

end DCAG.Duality

end
