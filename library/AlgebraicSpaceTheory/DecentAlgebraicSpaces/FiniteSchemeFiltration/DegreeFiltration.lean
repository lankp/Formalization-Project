/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/FiniteSchemeFiltration/DegreeFiltration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import SchemeTheory.MoreOnMorphisms.PseudoCoherentMorphism.FinitePresentation
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.ActionRelationDescent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.FiberPower
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FinitenessConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
public import SchemeTheory.MoreOnMorphisms.PerfectMorphism.Flat
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal

/-!
# The degree filtration of a quasi-compact algebraic space

Let `a : h_A ⟶ X` be a surjective étale morphism from an affine scheme to an algebraic space over
`S`, and let `W_n` be the scheme of `n + 1` pairwise distinct points of `A` over one point of `X`.
The images of `W_0, W_1, …` are a descending chain of open subspaces `X = D_0 ⊇ D_1 ⊇ …`. The
quotient `V_n` of `W_n` by the symmetric group is a separated scheme, étale and surjective over
`D_n`, and `V_n ⟶ D_n` is an isomorphism over every subspace that does not meet `D_{n + 1}`.

## Main results

* `AlgebraicGeometry.Space.exists_degreeFiltration_step`: one step of the filtration, with its chart
* `AlgebraicGeometry.Space.succ_le_of_class_mem_range_distinctFiberPowerHom`: the fibre of `a` over
  a field-valued point in `D_n` has degree at least `n + 1` if it is finite locally free

## References

* [Stacks Project, Tag 07S9](https://stacks.math.columbia.edu/tag/07S9)
* [GruRay, Proposition 5.7.8]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.Morphisms

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Field-valued points and liftings -/

/-- A field-valued point of `G` whose class lies in the image of `f : F ⟶ G` lifts to `F` after an
extension of the field. -/
theorem exists_extension_comp_eq_fieldMorphism {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G)
    (z : FieldValuedPoint B S hS G) (hz : z.class ∈ Set.range (pointsMap B S hS F f)) :
    ∃ (r : FieldValuedPoint B S hS G) (e : r.siteObject ⟶ z.siteObject)
    (v : yoneda.obj r.siteObject ⟶ F),
      yoneda.map e ≫ fieldMorphism B S hS G z = fieldMorphism B S hS G r ∧ v ≫ f =
        fieldMorphism B S hS G r := by
  obtain ⟨w, hw⟩ := hz
  obtain ⟨w, rfl⟩ := Quot.exists_rep w
  obtain ⟨r, ⟨a, ha⟩, ⟨b, hb⟩⟩ := (FieldValuedPoint.class_eq_class_iff B S hS G _ z).1 hw
  refine ⟨r, b, yonedaEquiv.symm (F.map a.op w.value), ?_, ?_⟩
  · rw [yonedaEquiv_symm_naturality_left, hb]
  · rw [yonedaEquiv_symm_naturality_right]
    exact congrArg yonedaEquiv.symm ((NatTrans.naturality_apply f a.op w.value).trans ha)

/-- Let `q : V ⟶ M` be a surjective morphism of schemes over `S`. A morphism from the spectrum of a
field to `M` lifts to `V` after an extension of the field. -/
private theorem exists_extension_comp_eq {V M : BigFppfOver B S hS} (q : V ⟶ M)
    (hq : Surjective ((BigFppfOver.toScheme B S hS).map q)) {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (z : FieldValuedPoint B S hS F) (m : z.siteObject ⟶ M) :
    ∃ (r : FieldValuedPoint B S hS F) (e : r.siteObject ⟶ z.siteObject) (v : r.siteObject ⟶ V),
      F.map e.op z.value = r.value ∧ v ≫ q = e ≫ m := by
  let z' : FieldValuedPoint B S hS (yoneda.obj M) := ⟨z.carrier, z.contained, z.toBase, m⟩
  have hs : IsSurjective B S hS (yoneda.map q) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS _ (isAlgebraicSpace_yoneda B S hS M) V _).1
      (presheaf_yoneda_map_of_inverseImage B S hS inferInstance _ hq)
  obtain ⟨r, e, v, he, hv⟩ := exists_extension_comp_eq_fieldMorphism B S hS (yoneda.map q) z' (hs _)
  refine ⟨⟨r.carrier, r.contained, r.toBase, F.map e.op z.value⟩, e, yoneda.preimage v, rfl,
    yoneda.map_injective ?_⟩
  have hm : fieldMorphism B S hS _ z' = yoneda.map m := yonedaEquiv.symm_apply_eq.2
    (yonedaEquiv_yoneda_map m).symm
  rw [Functor.map_comp, Functor.map_preimage, hv, ← he, hm, ← Functor.map_comp]

/-- Let `r` be the rank of a finite locally free scheme over a field. It has at most `r` rational
points. -/
private theorem card_le_of_isFiniteLocallyFreeOfRank {k : Type u} [Field k] {Y : Scheme.{u}}
    (p : Y ⟶ Spec (.of k))
    (r : ℕ) [IsFiniteLocallyFreeOfRank p r] {n : ℕ} (s : Fin n → (Spec (.of k) ⟶ Y))
    (hs : Function.Injective s) (hsp : ∀ i, s i ≫ p = 𝟙 _) : n ≤ r := by
  have : IsAffine Y := isAffine_of_isAffineHom p
  let φ := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  let : Algebra k Γ(Y, ⊤) := φ.hom.toAlgebra
  obtain ⟨hfinite, hrank⟩ := finite_and_finrank_sections_of_isFiniteLocallyFreeOfRank p r
  have : Module.Finite k Γ(Y, ⊤) := hfinite
  have hc (i : Fin n) : φ ≫ (s i).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom = 𝟙 _ := by
    have h := congrArg Scheme.Hom.appTop (hsp i)
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.id_appTop] at h
    simp only [φ, Category.assoc, reassoc_of% h, Iso.inv_hom_id]
  let t (i : Fin n) : Γ(Y, ⊤) →ₐ[k] k :=
    { __ := ((s i).appTop ≫ (Scheme.ΓSpecIso (.of k)).hom).hom
      commutes' := fun x ↦ congrArg (fun a : CommRingCat.of k ⟶ CommRingCat.of k ↦ a.hom x) (hc i) }
  have ht : Function.Injective t := fun i j hij ↦
    hs (ext_of_isAffine ((cancel_mono (Scheme.ΓSpecIso (.of k)).hom).1
      (CommRingCat.hom_ext (congrArg AlgHom.toRingHom hij))))
  simpa only [Nat.card_fin] using
    (Nat.card_le_card_of_injective t ht).trans ((card_algHom_le_finrank k Γ(Y, ⊤) k).trans_eq hrank)

/-! ### The steps of the filtration -/

variable {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {A : BigFppfOver B S hS} (a : yoneda.obj A ⟶ X)
  (hf : yoneda.relativelyRepresentable a) (ho : IsOpenImmersion B S hS (pullback.diagonal a))
  (hc : IsClosedImmersion B S hS (pullback.diagonal a)) (n : ℕ)

/-- Let the class of a field-valued point `z` lie in the image of the scheme of `n + 1` pairwise
distinct points of `A`. If the fibre of `a` over `z` is finite locally free of rank `r`, then
`n + 1 ≤ r`. -/
theorem succ_le_of_class_mem_range_distinctFiberPowerHom (z : FieldValuedPoint B S hS X)
    (hz : z.class ∈ Set.range (pointsMap B S hS _ (distinctFiberPowerHom B S hS a hf ho hc n)))
    {R : BigFppfOver B S hS} {fst : yoneda.obj R ⟶ yoneda.obj A} {snd : R ⟶ z.siteObject}
    (hpb : IsPullback fst (yoneda.map snd) a (fieldMorphism B S hS X z)) {r : ℕ}
    (hr : IsFiniteLocallyFreeOfRank ((BigFppfOver.toScheme B S hS).map snd) r) : n + 1 ≤ r := by
  obtain ⟨p, e, v, he, hv⟩ := exists_extension_comp_eq_fieldMorphism B S hS _ z hz
  let T := BigFppfOver.toScheme B S hS
  let v' := yoneda.preimage v
  have hv' : yoneda.map v' ≫ distinctFiberPowerHom B S hS a hf ho hc n = fieldMorphism B S hS X
    p := by
    rw [Functor.map_preimage, hv]
  have hc' (i : Fin (n + 1)) : yoneda.map (v' ≫ distinctFiberPowerCoord B S hS a hf ho hc n i) ≫ a =
      yoneda.map e ≫ fieldMorphism B S hS X z := by
    rw [Functor.map_comp, Category.assoc, map_distinctFiberPowerCoord_comp, hv', he]
  let d (i : Fin (n + 1)) : p.siteObject ⟶ R := yoneda.preimage (hpb.lift _ _ (hc' i))
  have hd₁ (i : Fin (n + 1)) : yoneda.map (d i) ≫ fst =
      yoneda.map (v' ≫ distinctFiberPowerCoord B S hS a hf ho hc n i) := by
    rw [Functor.map_preimage, hpb.lift_fst]
  have hd₂ (i : Fin (n + 1)) : d i ≫ snd = e :=
    yoneda.map_injective (by rw [Functor.map_comp, Functor.map_preimage, hpb.lift_snd])
  have : IsFiniteLocallyFreeOfRank (pullback.snd (T.map snd) (T.map e)) r :=
    IsFiniteLocallyFreeOfRank.of_isPullback (IsPullback.of_hasPullback (T.map snd) (T.map e))
  refine card_le_of_isFiniteLocallyFreeOfRank (k := p.carrier) (pullback.snd (T.map snd) (T.map e))
    r
    (fun i ↦ pullback.lift (T.map (d i)) (𝟙 _) (by rw [← T.map_comp, hd₂, Category.id_comp]))
      (fun i j hij ↦ ?_)
    fun i ↦ pullback.lift_snd _ _ _
  refine injective_comp_distinctFiberPowerCoord B S hS a hf ho hc
    (inferInstanceAs (Nonempty (Spec (.of p.carrier)))) v' (yoneda.map_injective ?_)
  have h := congrArg (· ≫ pullback.fst (T.map snd) (T.map e)) hij
  simp only [pullback.lift_fst] at h
  rw [← hd₁, ← hd₁, T.map_injective h]

/-- The image of the scheme of `n + 2` distinct points is contained in the image of the scheme of
`n + 1` distinct points. -/
theorem range_pointsMap_distinctFiberPowerHom_succ_subset :
    Set.range (pointsMap B S hS _ (distinctFiberPowerHom B S hS a hf ho hc (n + 1))) ⊆
      Set.range (pointsMap B S hS _ (distinctFiberPowerHom B S hS a hf ho hc n)) := by
  obtain ⟨s, hs⟩ := exists_comp_distinctFiberPowerCoord_eq B S hS a hf ho hc (Fin.succEmb (n + 1))
  have h : yoneda.map s ≫ distinctFiberPowerHom B S hS a hf ho hc n =
      distinctFiberPowerHom B S hS a hf ho hc (n + 1) := by
    rw [← map_distinctFiberPowerCoord_comp B S hS a hf ho hc n 0, ← Category.assoc,
      ← Functor.map_comp, hs,
      map_distinctFiberPowerCoord_comp]
  rw [← h, pointsMap_comp]
  exact Set.range_comp_subset_range _ _

/-- If `a : h_A ⟶ X` is surjective, then so is the morphism to `X` from the scheme of one point of
`A`. -/
theorem range_pointsMap_distinctFiberPowerHom_zero (ha : IsSurjective B S hS a) :
    Set.range (pointsMap B S hS _ (distinctFiberPowerHom B S hS a hf ho hc 0)) = Set.univ := by
  obtain ⟨l, hl⟩ := exists_lift_distinctFiberPower B S hS a hf ho hc (n := 0) a (fun _ ↦ 𝟙 A)
    (fun _ ↦ by simp) fun x ↦ ⟨_, (schemePointRepresentative B S hS _ x).siteHom,
      subsingleton_toScheme_siteObject B S hS _ _,
      ⟨IsLocalRing.closedPoint _, schemePointRepresentative_point B S hS _ x⟩, fun _ _ _ ↦
        Fin.ext (by lia)⟩
  have h : yoneda.map l ≫ distinctFiberPowerHom B S hS a hf ho hc 0 = a := by
    rw [← map_distinctFiberPowerCoord_comp B S hS a hf ho hc 0 0, ← Category.assoc,
      ← Functor.map_comp, hl]
    simp
  have hs : Function.Surjective (pointsMap B S hS _ a) := ha
  rw [← h, pointsMap_comp] at hs
  exact hs.of_comp.range_eq

/-- Two morphisms from a scheme to `G ×_F M` that agree on `G` agree after every base change `k` for
which their components to `M` do. -/
private theorem yoneda_map_comp_eq_of_fst_eq {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {M R T : BigFppfOver B S hS} {i : G ⟶ F} {h : yoneda.obj M ⟶ F}
    {α β : yoneda.obj T ⟶ pullback i h}
    (hαβ : α ≫ pullback.fst i h = β ≫ pullback.fst i h) {k : R ⟶ T}
    (hk : k ≫ yoneda.preimage (α ≫ pullback.snd i h) =
      k ≫ yoneda.preimage (β ≫ pullback.snd i h)) :
    yoneda.map k ≫ α = yoneda.map k ≫ β := by
  have h := congrArg yoneda.map hk
  rw [Functor.map_comp, Functor.map_comp, Functor.map_preimage, Functor.map_preimage] at h
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, Category.assoc, hαβ]
  · rw [Category.assoc, Category.assoc, h]

/-- Let `q : W_n ⟶ M` and `h : M ⟶ D` induce the morphism from `W_n` to `X`, and let `γ` be a
morphism from a scheme to `Z ×_D M`. If `u` lifts the second component of `γ` along `q` after the
base change `k`, then `u` lies over the first component of `γ`. -/
private theorem map_comp_distinctFiberPowerHom_eq {M : BigFppfOver B S hS}
    {q : distinctFiberPower B S hS a hf ho hc n ⟶ M} {D : Subfunctor X}
    {h : yoneda.obj M ⟶ D.toFunctor}
    (hh : yoneda.map q ≫ h ≫ D.ι = distinctFiberPowerHom B S hS a hf ho hc n)
    {Z : Subfunctor D.toFunctor} {Y T : BigFppfOver B S hS} (k : Y ⟶ T)
    (γ : yoneda.obj T ⟶ pullback Z.ι h) (u : Y ⟶ distinctFiberPower B S hS a hf ho hc n)
    (hu : u ≫ q = k ≫ yoneda.preimage (γ ≫ pullback.snd Z.ι h)) :
    yoneda.map u ≫ distinctFiberPowerHom B S hS a hf ho hc n =
      yoneda.map k ≫ (γ ≫ pullback.fst Z.ι h) ≫ Z.ι ≫ D.ι := by
  rw [← hh, ← Category.assoc, ← Functor.map_comp, hu, Functor.map_comp, Functor.map_preimage]
  simp only [Category.assoc, pullback.condition_assoc]

/-- Let `q : W_n ⟶ M` be a surjective morphism invariant under the symmetric group and let
`h : h_M ⟶ D` be a morphism to a subspace `D` of `X` that induces the morphism from `W_n` to `X`.
Let `Z` be a subspace of `D` that does not meet the image of `W_{n + 1}`. Then `h` is universally
injective over `Z`. -/
private theorem universallyInjective_pullback_fst {M : BigFppfOver B S hS}
    {q : distinctFiberPower B S hS a hf ho hc n ⟶ M}
    (hq : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hinv : ∀ σ, (distinctFiberPowerAut B S hS a hf ho hc n σ).asIso.hom ≫ q = q) {D : Subfunctor X}
    {h : yoneda.obj M ⟶ D.toFunctor}
    (hh : yoneda.map q ≫ h ≫ D.ι = distinctFiberPowerHom B S hS a hf ho hc n)
    (Z : Subfunctor D.toFunctor)
    (hZ : Disjoint (Set.range (pointsMap B S hS Z.toFunctor (Z.ι ≫ D.ι)))
      (Set.range (pointsMap B S hS _ (distinctFiberPowerHom B S hS a hf ho hc (n + 1))))) :
    UniversallyInjective B S hS (pullback.fst Z.ι h) := by
  refine universallyInjective_of_fieldPoints B S hS _ fun p y hy ↦ ?_
  let α := fieldMorphism B S hS _ p
  let β : yoneda.obj p.siteObject ⟶ pullback Z.ι h := yonedaEquiv.symm y
  have hαβ : α ≫ pullback.fst Z.ι h = β ≫ pullback.fst Z.ι h :=
    (yonedaEquiv_symm_naturality_right _ _ _).trans
      ((congrArg yonedaEquiv.symm hy).trans (yonedaEquiv_symm_naturality_right _ _ _).symm)
  let m₁ := yoneda.preimage (α ≫ pullback.snd Z.ι h)
  let m₂ := yoneda.preimage (β ≫ pullback.snd Z.ι h)
  obtain ⟨r, e, v, he, hv⟩ := exists_extension_comp_eq B S hS q hq p m₁
  obtain ⟨r', e', v', he', hv'⟩ := exists_extension_comp_eq B S hS q hq r (e ≫ m₂)
  have hw₁ := map_comp_distinctFiberPowerHom_eq B S hS a hf ho hc n hh (e' ≫ e) α (e' ≫ v)
    (by rw [Category.assoc, hv, Category.assoc])
  have hw₂ := map_comp_distinctFiberPowerHom_eq B S hS a hf ho hc n hh (e' ≫ e) β v'
    (by rw [hv', Category.assoc])
  rw [← hαβ] at hw₂
  have key : (e' ≫ e) ≫ m₁ = (e' ≫ e) ≫ m₂ := by
    obtain ⟨σ, hσ⟩ | ⟨l, hl⟩ := exists_distinctFiberPowerAut_eq_or_exists_lift B S hS a hf ho hc n
      (inferInstanceAs (Subsingleton (Spec (.of r'.carrier))))
      (inferInstanceAs (Nonempty (Spec (.of r'.carrier)))) (e' ≫ v) v' (hw₁.trans hw₂.symm)
    · rw [Category.assoc, Category.assoc, ← hv', ← hσ, ← hv, Category.assoc, Category.assoc, hinv]
    · let x := (r'.tautological B S hS).class
      refine (Set.disjoint_left.1 hZ
        ⟨pointsMap B S hS _ (yoneda.map (e' ≫ e) ≫ α ≫ pullback.fst Z.ι h) x, ?_⟩
        ⟨pointsMap B S hS _ (yoneda.map l) x, rfl⟩).elim
      simp only [← Function.comp_apply (f := pointsMap B S hS _ _), ← pointsMap_comp, hl, hw₁,
        Category.assoc]
  refine ⟨⟨r'.carrier, r'.contained, r'.toBase, (pullback Z.ι h).map (e' ≫ e).op p.value⟩, e' ≫ e,
    rfl, yonedaEquiv.symm.injective ?_⟩
  rw [← yonedaEquiv_symm_naturality_left, ← yonedaEquiv_symm_naturality_left]
  exact (yoneda_map_comp_eq_of_fst_eq B S hS hαβ key).symm

/-- Let `q : W_n ⟶ M` be a surjective morphism invariant under the symmetric group and let
`h : h_M ⟶ D` be a surjective étale morphism to a subspace `D` of `X` that induces the morphism from
`W_n` to `X`. Then `h` is an isomorphism over every subspace of `D` that does not meet the image of
`W_{n + 1}`. -/
private theorem isIso_pullback_fst {M : BigFppfOver B S hS}
    {q : distinctFiberPower B S hS a hf ho hc n ⟶ M}
    (hq : Surjective ((BigFppfOver.toScheme B S hS).map q))
    (hinv : ∀ σ, (distinctFiberPowerAut B S hS a hf ho hc n σ).asIso.hom ≫ q = q) {D : Subfunctor X}
    {h : yoneda.obj M ⟶ D.toFunctor}
    (hh : yoneda.map q ≫ h ≫ D.ι = distinctFiberPowerHom B S hS a hf ho hc n)
    (hD : IsAlgebraicSpace B S hS D.toFunctor) (het : IsEtale B S hS h)
    (hs : IsSurjective B S hS h) (Z : Subfunctor D.toFunctor)
    (hZ : IsAlgebraicSpace B S hS Z.toFunctor)
    (hdisj : Disjoint (Set.range (pointsMap B S hS Z.toFunctor (Z.ι ≫ D.ι)))
      (Set.range (pointsMap B S hS _ (distinctFiberPowerHom B S hS a hf ho hc (n + 1))))) :
    IsIso (pullback.fst Z.ι h) := by
  have hM := isAlgebraicSpace_yoneda B S hS M
  have hP := isAlgebraicSpace_pullback B S hS Z.ι h hZ hM hD
  have het' := isEtale_pullback_fst B S hS hZ hD hM Z.ι h het
  have := mono_of_isOpenImmersion_diagonal_of_universallyInjective B S hS hP _
    (isOpenImmersion_diagonal_of_isUnramified B S hS hP hZ _ (isUnramified_of_isEtale B S hS het'))
    (universallyInjective_pullback_fst B S hS a hf ho hc n hq hinv hh Z hdisj)
  have := isLocallySurjective_of_surjective_flat_locallyOfFinitePresentation B S hS hP hZ _
    (isSurjective_pullback_fst B S hS hZ hD hM Z.ι h hs) (isFlat_of_isEtale B S hS het')
    (isLocallyOfFinitePresentation_of_isEtale B S hS het')
  exact Presheaf.isIso_of_mono_of_isLocallySurjective (BigFppfOver.topology B S hS) hP.isSheaf
    hZ.isSheaf _

/-- If `a : h_A ⟶ X` is étale and separated, then the first projection from the scheme of `n + 1`
pairwise distinct points to `A` is étale and separated. -/
private theorem etale_and_isSeparated_distinctFiberPowerCoord (hX : IsAlgebraicSpace B S hS X)
    (ha : IsEtale B S hS a) :
    Etale ((BigFppfOver.toScheme B S hS).map (distinctFiberPowerCoord B S hS a hf ho hc n 0)) ∧
      _root_.AlgebraicGeometry.IsSeparated
        ((BigFppfOver.toScheme B S hS).map (distinctFiberPowerCoord B S hS a hf ho hc n 0)) :=
  ⟨property_map_distinctFiberPowerCoord B S hS a hf ho hc n @Etale.{u}
      (fun _ _ f (_ : _root_.AlgebraicGeometry.IsOpenImmersion f) ↦ inferInstance)
      (presheaf_etale_of_isEtale B S hS ha) 0,
    property_map_distinctFiberPowerCoord B S hS a hf ho hc n
      @_root_.AlgebraicGeometry.IsSeparated.{u}
      (fun _ _ f (_ : _root_.AlgebraicGeometry.IsOpenImmersion f) ↦ inferInstance)
      ((isSeparated_iff_presheaf B S hS a (isAlgebraicSpace_yoneda B S hS A) hX hf).1 hc) 0⟩

/-- The quotient `q : W_n ⟶ M` of the scheme of `n + 1` pairwise distinct points of `A` over one
point of `X` by the symmetric group is finite and surjective, `M` is separated, and the morphism
`W_n ⟶ X` factors through an étale morphism `M ⟶ X`. -/
private theorem exists_quotient_distinctFiberPower (hX : IsAlgebraicSpace B S hS X)
    (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A)) (ha : IsEtale B S hS a) :
    ∃ (M : BigFppfOver B S hS) (q : distinctFiberPower B S hS a hf ho hc n ⟶ M)
      (m : yoneda.obj M ⟶ X),
      _root_.AlgebraicGeometry.IsFinite ((BigFppfOver.toScheme B S hS).map q) ∧
      Surjective ((BigFppfOver.toScheme B S hS).map q) ∧
      Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj M) ∧
      (∀ σ, (distinctFiberPowerAut B S hS a hf ho hc n σ).asIso.hom ≫ q = q) ∧
      yoneda.map q ≫ m = distinctFiberPowerHom B S hS a hf ho hc n ∧
      (MorphismProperty.inverseImage (@Etale.{u}) (BigFppfOver.toScheme B S hS)).presheaf m := by
  let c := (BigFppfOver.toScheme B S hS).map (distinctFiberPowerCoord B S hS a hf ho hc n 0)
  obtain ⟨_, _⟩ : Etale c ∧ _root_.AlgebraicGeometry.IsSeparated c :=
    etale_and_isSeparated_distinctFiberPowerCoord B S hS a hf ho hc n hX ha
  have := locallyQuasiFinite_of_etale c
  obtain ⟨M, q, hqfin, hqet, hqs, hinv, hdesc⟩ := exists_finite_etale_quotient B S hS
    (distinctFiberPowerAut B S hS a hf ho hc n)
    (fun T g hT ↦ injective_comp_distinctFiberPowerAut B S hS a hf ho hc n hT g)
    fun E hE ↦ exists_isAffineOpen_containing_finite_of_locallyQuasiFinite c hE
  obtain ⟨m, hm⟩ := hdesc X hX.isSheaf _ (map_distinctFiberPowerAut_comp_hom B S hS a hf ho hc n)
  have : Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj
      (distinctFiberPower B S hS a hf ho hc n)) :=
    ⟨terminal.comp_from c ▸ inferInstanceAs (_root_.AlgebraicGeometry.IsSeparated
      (c ≫ terminal.from ((BigFppfOver.toScheme B S hS).obj A)))⟩
  exact ⟨M, q, m, hqfin, hqs, Scheme.isSeparated_of_surjective_universallyClosed
    ((BigFppfOver.toScheme B S hS).map q), hinv, hm, etale_of_comp_surjective_etale B S hS hX q m
      (hm ▸ presheaf_etale_distinctFiberPowerHom B S hS a hf ho hc n
        (presheaf_etale_of_isEtale B S hS ha))⟩

/-- Let `a : h_A ⟶ X` be a surjective étale morphism from an affine scheme to an algebraic space.
The image of the scheme of `n + 1` pairwise distinct points of `A` over one point of `X` is an open
subspace `D`, and the quotient `M` of that scheme by the symmetric group is a separated scheme,
étale and surjective over `D`. The morphism `M ⟶ D` is an isomorphism over each subspace that does
not meet the image of the scheme of `n + 2` pairwise distinct points. If `a` is quasi-compact, then
so is `M`. -/
theorem exists_degreeFiltration_step (hX : IsAlgebraicSpace B S hS X)
    (hA : IsAffine ((BigFppfOver.toScheme B S hS).obj A)) (ha : IsEtale B S hS a) :
    ∃ (D : Subfunctor X) (M : BigFppfOver B S hS) (h : yoneda.obj M ⟶ D.toFunctor),
      IsOpenSubspace B S hS D ∧
      Set.range (pointsMap B S hS D.toFunctor D.ι) =
        Set.range (pointsMap B S hS _ (distinctFiberPowerHom B S hS a hf ho hc n)) ∧
      (IsQuasiCompact B S hS a → CompactSpace ((BigFppfOver.toScheme B S hS).obj M)) ∧
      Scheme.IsSeparated ((BigFppfOver.toScheme B S hS).obj M) ∧
      (MorphismProperty.inverseImage (@Surjective.{u}) (BigFppfOver.toScheme B S hS)).presheaf h ∧
      IsEtale B S hS h ∧
      ∀ Z : Subfunctor D.toFunctor, IsAlgebraicSpace B S hS Z.toFunctor →
        Disjoint (Set.range (pointsMap B S hS Z.toFunctor (Z.ι ≫ D.ι)))
          (Set.range (pointsMap B S hS _ (distinctFiberPowerHom B S hS a hf ho hc (n + 1)))) →
        IsIso (pullback.fst Z.ι h) := by
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨M, q, m, hqfin, hqs, hsep, hinv, hm, hmet⟩ :=
    exists_quotient_distinctFiberPower B S hS a hf ho hc n hX hA ha
  obtain ⟨D, h, hD, hhD, hhs, hhet, hrange⟩ := exists_isOpenSubspace_etaleImage B S hS hX M m hmet
  have hM := isAlgebraicSpace_yoneda B S hS M
  have hqs' : IsSurjective B S hS (yoneda.map q) :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS _ hM _ _).1
      (presheaf_yoneda_map_of_inverseImage B S hS inferInstance _ hqs)
  have hhs' := (presheafSurjective_iff_isSurjective_yoneda B S hS _ hD.1 M h).1 hhs
  have hhet' := (isEtale_iff_presheaf_of_yoneda B S hS h).2 hhet
  refine ⟨D, M, h, hD, ?_, fun hqc ↦ ?_, hsep, hhs, hhet', fun Z hZ hdisj ↦ ?_⟩
  · rw [hrange, ← hm, pointsMap_comp, Set.range_comp, Function.Surjective.range_eq hqs',
      Set.image_univ]
  · have := compactSpace_distinctFiberPower B S hS a hf ho hc n hqc
      (Scheme.compactSpace_of_isAffine _)
    exact (T.map q).surjective.compactSpace (T.map q).continuous
  · exact isIso_pullback_fst B S hS a hf ho hc n hqs hinv (by rw [hhD, hm]) hD.1 hhet' hhs' Z hZ
      hdisj

end AlgebraicGeometry.Space

end
