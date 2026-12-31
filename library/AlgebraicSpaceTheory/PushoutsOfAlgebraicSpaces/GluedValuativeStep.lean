/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NagataCompactification/GluedValuativeStep.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Valuative.ClosedPointGeneric
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.FlatCoverNearClosure

/-!
# Extending points of a glued space over valuation rings

Let `U` be an algebraic space over `Y` and `(U₂ ⊆ U, f : U₁ ⟶ U)` an elementary distinguished
square. Let `U₁` be open in `X₁` and `U₂` open in `X₂`, and glue `U` with an open subspace of `X₁`
along `U₁` into `W₁`, and with an open subspace of `X₂` along `U₂` into `W₂`.  A morphism from the
fraction field of a valuation ring to `U` over `Y` extends, after an extension of valuation rings,
to `W₁` or to `W₂`.

## Main results

* `AlgebraicGeometry.Space.ValuativeSquare.exists_lift_of_range_subset_closedSet`: a point over `U ∖
  U₂` extends to `W₁`
* `AlgebraicGeometry.Space.ValuativeSquare.exists_lift_of_isFlat`,
  `AlgebraicGeometry.Space.ValuativeSquare.exists_lift_of_range_subset_openSubspace`: a point of
  `U₂` extends to `W₁` or to `W₂`
* `AlgebraicGeometry.Space.ValuativeSquare.exists_lift_of_isElementaryDistinguishedSquare`: every
  point extends to `W₁` or to `W₂`

## References

* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology

universe u

namespace AlgebraicGeometry.Space

namespace ValuativeSquare

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

variable {Y U X₁ V₁ U₁ W₁ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {p : U ⟶ Y}

/-- The spectrum of the fraction field in a valuative square has at most one point. -/
theorem subsingleton_points_generic (q : ValuativeSquare p) :
    Subsingleton (points B S hS (yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)))) := by
  have : Subsingleton ((BigFppfOver.toScheme B S hS).obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base))) :=
    (inferInstance : Subsingleton (PrimeSpectrum q.K))
  exact (schemePointsHomeomorph B S hS _).injective.subsingleton

/-- A morphism from a representable into `X` whose points lie in an open set `N` factors through
the open subspace of `X` on `N`. -/
private theorem exists_comp_ι_eq_openSubspaceOfPoints {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) {Nset : Set (points B S hS X)} (hNo : IsOpen Nset)
    {T : BigFppfOver B S hS} (φ : yoneda.obj T ⟶ X) (hφ : Set.range (pointsMap B S hS _ φ) ⊆ Nset) :
    ∃ φN : yoneda.obj T ⟶ (openSubspaceOfPoints B S hS X Nset).toFunctor,
      φN ≫ (openSubspaceOfPoints B S hS X Nset).ι = φ :=
  (factorsThrough_openSubspace_iff_points B S hS hX (isAlgebraicSpace_yoneda B S hS _) _
    (isOpenSubspace_openSubspaceOfPoints B S hS hX Nset hNo) φ).2
    (by rwa [range_pointsMap_ι_openSubspaceOfPoints])

/-- Let `N ⊆ X` be an open subspace and `U' ⟶ N ⟶ W` morphisms, with `N ⟶ W ⟶ Y` equal to `N ⟶ X ⟶
Y`.  A morphism `φ : T ⟶ X` into `N` whose restriction to `T'` comes from `c : T' ⟶ U'` gives a
morphism `T ⟶ W` over `Y` which restricts to `T' ⟶ U' ⟶ W`. -/
private theorem exists_comp_eq_of_range_subset_openSubspaceOfPoints
    {X W U' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {Nset : Set (points B S hS X)} (hNo : IsOpen Nset)
    {hN' : (openSubspaceOfPoints B S hS X Nset).toFunctor ⟶ W} {g : W ⟶ Y} {π : X ⟶ Y}
    (hg : hN' ≫ g = (openSubspaceOfPoints B S hS X Nset).ι ≫ π)
    (jN : U' ⟶ (openSubspaceOfPoints B S hS X Nset).toFunctor) {T T' : BigFppfOver B S hS}
    (φ : yoneda.obj T ⟶ X) (hφ : Set.range (pointsMap B S hS _ φ) ⊆ Nset)
    (κ : yoneda.obj T' ⟶ yoneda.obj T) (c : yoneda.obj T' ⟶ U')
    (hc : κ ≫ φ = c ≫ jN ≫ (openSubspaceOfPoints B S hS X Nset).ι) :
    ∃ h : yoneda.obj T ⟶ W, κ ≫ h = c ≫ jN ≫ hN' ∧ h ≫ g = φ ≫ π := by
  obtain ⟨φN, hφN⟩ := exists_comp_ι_eq_openSubspaceOfPoints hX hNo φ hφ
  have hgen : κ ≫ φN = c ≫ jN :=
    (cancel_mono (openSubspaceOfPoints B S hS X Nset).ι).1
      (by rw [Category.assoc, hφN, hc, Category.assoc])
  exact ⟨φN ≫ hN', by rw [reassoc_of% hgen], by rw [Category.assoc, hg, reassoc_of% hφN]⟩

/-- If `f : U₁ ⟶ U` is an isomorphism over the reduced closed subspace on `Z ⊆ |U|`, then a morphism
from the spectrum of the fraction field in a valuative square to `U` over `Z` factors through `f`.
-/
private theorem exists_comp_eq_of_range_subset_closedSet (hU : IsAlgebraicSpace B S hS U)
    {f : U₁ ⟶ U} {Zs : Set (points B S hS U)} (hZs : IsClosed Zs)
    (hiso : IsIso ((reducedClosedSubspace B S hS U hU Zs hZs).fromPreimage f))
    {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
    (γ : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U)
    (hγ : Set.range (pointsMap B S hS _ γ) ⊆ Zs) :
    ∃ γ₁ : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U₁, γ₁ ≫ f = γ := by
  have hred : HasEtaleLocalProperty B S hS (yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)))
      (fun Y : Scheme.{u} ↦ IsReduced Y) := by
    refine hasEtaleLocalProperty_of_representable B S hS _ _ _ (Iso.refl _) ?_
    change IsReduced (Spec (.of q.K))
    infer_instance
  obtain ⟨γ', hγ'⟩ := (exists_lift_reducedClosedSubspace_iff_pointsMap_range_subset B S hS U hU
    Zs hZs (isAlgebraicSpace_yoneda B S hS _) hred γ).2 hγ
  refine ⟨γ' ≫ inv ((reducedClosedSubspace B S hS U hU Zs hZs).fromPreimage f) ≫
    ((reducedClosedSubspace B S hS U hU Zs hZs).preimage f).ι, ?_⟩
  rw [Category.assoc, Category.assoc, ← Subfunctor.fromPreimage_ι, IsIso.inv_hom_id_assoc, hγ']

/-- Let `π₁ : X₁ ⟶ Y` satisfy the existence part of the valuative criterion, `ι₁ : V₁ ⟶ X₁` and
`ψ₁ : V₁ ⟶ U` be morphisms over `Y`, and `j : U₁ ⟶ V₁` be such that `f = j ≫ ψ₁` is an isomorphism
over the reduced closed subspace on `Z ⊆ |U|`.  Let `N ⊆ X₁` be an open subspace containing the
closure of `f⁻¹ Z`, and `U₁ ⟶ N ⟶ W₁` equal to `U₁ ⟶ U ⟶ W₁`, over `Y`.  Then a morphism
`γ : Spec K ⟶ U` over `Z` which is compatible with `σ : Spec A ⟶ Y` extends, after a dominating
extension, to `Spec A ⟶ W₁` over `σ`. -/
theorem exists_lift_of_range_subset_closedSet (hU : IsAlgebraicSpace B S hS U)
    {π₁ : X₁ ⟶ Y} (hπ₁ : ValuativeCriterion.Existence π₁) {ι₁ : V₁ ⟶ X₁} {ψ₁ : V₁ ⟶ U}
    (h₁ : ψ₁ ≫ p = ι₁ ≫ π₁) {j : U₁ ⟶ V₁} (Zs : Set (points B S hS U)) (hZs : IsClosed Zs)
    (hiso : IsIso ((reducedClosedSubspace B S hS U hU Zs hZs).fromPreimage (j ≫ ψ₁)))
    (Nset : Set (points B S hS X₁)) (hNo : IsOpen Nset) (hX₁ : IsAlgebraicSpace B S hS X₁)
    (hN : closure (pointsMap B S hS U₁ (j ≫ ι₁) '' (pointsMap B S hS U₁ (j ≫ ψ₁) ⁻¹' Zs)) ⊆ Nset)
    {jN : U₁ ⟶ (openSubspaceOfPoints B S hS X₁ Nset).toFunctor}
    (hjN : jN ≫ (openSubspaceOfPoints B S hS X₁ Nset).ι = j ≫ ι₁)
    {hN' : (openSubspaceOfPoints B S hS X₁ Nset).toFunctor ⟶ W₁} {a : U ⟶ W₁} {g : W₁ ⟶ Y}
    (hsq : jN ≫ hN' = (j ≫ ψ₁) ≫ a) (hg : hN' ≫ g = (openSubspaceOfPoints B S hS X₁ Nset).ι ≫ π₁)
    {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
    (γ : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U)
    (σ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ Y)
    (hγσ : γ ≫ p = yoneda.map q.fracHom ≫ σ)
    (hγ : Set.range (pointsMap B S hS _ γ) ⊆ Zs) :
    ∃ (e : q.DominatingExtension)
      (h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₁),
      yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ a ∧
        h ≫ g = yoneda.map e.specialOver ≫ σ := by
  obtain ⟨γ₁, hγ₁f⟩ := exists_comp_eq_of_range_subset_closedSet hU hZs hiso q γ hγ
  have hγ₁Z : Set.range (pointsMap B S hS _ γ₁) ⊆ pointsMap B S hS U₁ (j ≫ ψ₁) ⁻¹' Zs := by
    rintro _ ⟨x, rfl⟩
    rw [Set.mem_preimage, ← pointsMap_comp_apply, hγ₁f]
    exact hγ ⟨x, rfl⟩
  obtain ⟨e, φ, hφgen, hφsp⟩ := exists_dominatingExtension_lift_of_existence q π₁ hπ₁
    (γ₁ ≫ j ≫ ι₁) σ (by
      rw [← hγσ, ← hγ₁f]
      simp only [Category.assoc, h₁])
  have hφN : Set.range (pointsMap B S hS _ φ) ⊆ Nset := by
    refine (e.square.range_subset_closure_range_fracHom_comp φ).trans
      ((closure_mono ?_).trans hN)
    rw [hφgen]
    rintro _ ⟨x, rfl⟩
    refine ⟨pointsMap B S hS _ γ₁ (pointsMap B S hS _ (yoneda.map e.genericOver) x),
      hγ₁Z ⟨_, rfl⟩, ?_⟩
    simp only [← pointsMap_comp_apply, Category.assoc]
  obtain ⟨h, hh₁, hh₂⟩ := exists_comp_eq_of_range_subset_openSubspaceOfPoints hX₁ hNo hg jN φ hφN
    (yoneda.map e.square.fracHom) (yoneda.map e.genericOver ≫ γ₁)
    (by rw [hφgen, hjN, Category.assoc])
  refine ⟨e, h, ?_, hh₂.trans hφsp⟩
  rw [hh₁, hsq, ← hγ₁f]
  simp only [Category.assoc]

/-- Let `t : E ⟶ X₂` be flat and `r : E ⟶ X₁` a morphism over `Y` into an open subspace `N ⊆ X₁`
with `N ∩ V₁ ⊆ U₁`, such that every scheme-valued point of `E` over `V₂` comes through `r` from a
point of `V₁` with the same image in `U`.  Let `φ : Spec A ⟶ X₂` send the closed point into the
image of `t` and the generic point to `U₂` by `γ'`.  Then `γ'` extends, after a dominating
extension, to `Spec A ⟶ W₁` over `φ ≫ π₂`. -/
theorem exists_lift_of_isFlat {U₂ X₂ V₂ E : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f' : X₀ ⟶ Y₀} (q : ValuativeSquare f')
    (hX₁ : IsAlgebraicSpace B S hS X₁) (hX₂ : IsAlgebraicSpace B S hS X₂)
    (hV₁ : IsAlgebraicSpace B S hS V₁) (hU₁ : IsAlgebraicSpace B S hS U₁)
    (hE : IsAlgebraicSpace B S hS E) {π₁ : X₁ ⟶ Y} {π₂ : X₂ ⟶ Y} {ι₁ : V₁ ⟶ X₁}
    (hι₁ : IsOpenImmersion B S hS ι₁) {ψ₁ : V₁ ⟶ U} {j : U₁ ⟶ V₁}
    (hj : IsOpenImmersion B S hS j) {ι₂ : V₂ ⟶ X₂} {ψ₂ : V₂ ⟶ U} {e₂ : U₂ ⟶ V₂} {i₂ : U₂ ⟶ U}
    (he₂ : e₂ ≫ ψ₂ = i₂)
    (Nset : Set (points B S hS X₁)) (hNo : IsOpen Nset)
    (hN₂ : Nset ∩ Set.range (pointsMap B S hS V₁ ι₁) ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι₁)))
    {jN : U₁ ⟶ (openSubspaceOfPoints B S hS X₁ Nset).toFunctor}
    (hjN : jN ≫ (openSubspaceOfPoints B S hS X₁ Nset).ι = j ≫ ι₁)
    {hN' : (openSubspaceOfPoints B S hS X₁ Nset).toFunctor ⟶ W₁} {a : U ⟶ W₁} {g : W₁ ⟶ Y}
    (hsq : jN ≫ hN' = (j ≫ ψ₁) ≫ a) (hg : hN' ≫ g = (openSubspaceOfPoints B S hS X₁ Nset).ι ≫ π₁)
    {t : E ⟶ X₂} (ht : IsFlat B S hS t) {r : E ⟶ X₁} (hr : r ≫ π₁ = t ≫ π₂)
    (hrN : Set.range (pointsMap B S hS E r) ⊆ Nset)
    (hfac : ∀ (T' : BigFppfOver B S hS) (s : yoneda.obj T' ⟶ E) (v : yoneda.obj T' ⟶ V₂),
      s ≫ t = v ≫ ι₂ → ∃ v₁ : yoneda.obj T' ⟶ V₁, v₁ ≫ ι₁ = s ≫ r ∧ v₁ ≫ ψ₁ = v ≫ ψ₂)
    (φ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ X₂)
    (γ' : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U₂)
    (hφgen : yoneda.map q.fracHom ≫ φ = γ' ≫ e₂ ≫ ι₂)
    (himage : pointsMap B S hS _ φ q.closedPoint ∈ Set.range (pointsMap B S hS E t)) :
    ∃ (e : q.DominatingExtension)
      (h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₁),
      yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ' ≫ i₂ ≫ a ∧
        h ≫ g = yoneda.map e.specialOver ≫ φ ≫ π₂ := by
  have : Mono ι₁ := mono_of_presheaf_isOpenImmersion hι₁
  obtain ⟨e, ψ', hψ'⟩ := q.exists_dominatingExtension_lift_of_isFlat hE hX₂ t ht φ himage
  have hst : (yoneda.map e.square.fracHom ≫ ψ') ≫ t =
      (yoneda.map e.genericOver ≫ γ' ≫ e₂) ≫ ι₂ := by
    rw [Category.assoc, hψ', ← Category.assoc, ← e.yonedaMap_genericOver_comp_fracHom,
      Category.assoc, hφgen]
    simp only [Category.assoc]
  obtain ⟨v₁, hv₁ι, hv₁ψ⟩ := hfac _ _ _ hst
  obtain ⟨u, hu⟩ := exists_comp_eq_of_isOpenImmersion_of_range_pointsMap_subset hU₁
    (isAlgebraicSpace_yoneda B S hS _) hV₁ hj v₁ (by
      rintro _ ⟨τ, rfl⟩
      have h1 : pointsMap B S hS _ ι₁ (pointsMap B S hS _ v₁ τ) ∈ Nset := by
        rw [← pointsMap_comp_apply, hv₁ι, pointsMap_comp_apply]
        exact hrN ⟨_, rfl⟩
      obtain ⟨w, hw⟩ := hN₂ ⟨h1, _, rfl⟩
      refine ⟨w, pointsMap_injective_of_mono B S hS ι₁ ?_⟩
      rw [← hw, pointsMap_comp_apply])
  obtain ⟨h, hh₁, hh₂⟩ := exists_comp_eq_of_range_subset_openSubspaceOfPoints hX₁ hNo hg jN (ψ' ≫ r)
    (by rw [pointsMap_comp, Set.range_comp]; exact (Set.image_subset_range _ _).trans hrN)
    (yoneda.map e.square.fracHom) u (by rw [hjN, reassoc_of% hu, hv₁ι, Category.assoc])
  refine ⟨e, h, ?_, by rw [hh₂, Category.assoc, hr, reassoc_of% hψ']⟩
  rw [hh₁, hsq, Category.assoc, reassoc_of% hu, reassoc_of% hv₁ψ, ← he₂]
  simp only [Category.assoc]

/-- A morphism `φ : Spec A ⟶ X₂` which sends the closed point into the open `V₂` and the generic
point to `U₂` gives a morphism `Spec A ⟶ V₂ ⟶ U ⟶ W` over `Y`. -/
private theorem exists_comp_eq_of_closedPoint_mem_range
    {U₂ X₂ V₂ W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX₂ : IsAlgebraicSpace B S hS X₂) (hV₂ : IsAlgebraicSpace B S hS V₂) {π₂ : X₂ ⟶ Y}
    {ι₂ : V₂ ⟶ X₂} (hι₂ : IsOpenImmersion B S hS ι₂) {ψ₂ : V₂ ⟶ U} (h₂ : ψ₂ ≫ p = ι₂ ≫ π₂)
    {e₂ : U₂ ⟶ V₂} {a : U ⟶ W} {g : W ⟶ Y} (ha : a ≫ g = p)
    {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
    (φ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ X₂)
    (hφ : pointsMap B S hS _ φ q.closedPoint ∈ Set.range (pointsMap B S hS V₂ ι₂))
    (c : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U₂)
    (hc : yoneda.map q.fracHom ≫ φ = c ≫ e₂ ≫ ι₂) :
    ∃ h : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ W,
      yoneda.map q.fracHom ≫ h = c ≫ e₂ ≫ ψ₂ ≫ a ∧ h ≫ g = φ ≫ π₂ := by
  have : Mono ι₂ := mono_of_presheaf_isOpenImmersion hι₂
  have hVo : IsOpen (Set.range (pointsMap B S hS V₂ ι₂)) :=
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ hι₂).isOpen_range
  obtain ⟨φV, hφV⟩ := exists_comp_eq_of_isOpenImmersion_of_range_pointsMap_subset hV₂
    (isAlgebraicSpace_yoneda B S hS _) hX₂ hι₂ φ (q.range_subset_of_closedPoint_mem φ hVo hφ)
  have hgen : yoneda.map q.fracHom ≫ φV = c ≫ e₂ :=
    (cancel_mono ι₂).1 (by rw [Category.assoc, hφV, hc, Category.assoc])
  exact ⟨φV ≫ ψ₂ ≫ a, by rw [reassoc_of% hgen],
    by rw [Category.assoc, Category.assoc, ha, h₂, reassoc_of% hφV]⟩

/-- Let `N₂` be the open subspace of `X₂` off the closure of `V₂ ∖ U₂`, and `W₂` the space glued
from `U` and `N₂` along `U₂`.  Let every point of `V₂` off `U₂` lie over `Z`, and let the flat `t :
E ⟶ X₂` of `exists_lift_of_isFlat` cover the closure of `ψ₂⁻¹ Z`.  Then a morphism `γ : Spec K ⟶ U`
into `U₂` which is compatible with `σ : Spec A ⟶ Y` extends, after a dominating extension, to `Spec
A ⟶ W₁` or to `Spec A ⟶ W₂` over `σ`. -/
theorem exists_lift_of_range_subset_openSubspace {U₂ : Subfunctor U}
    {X₂ V₂ E W₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : IsAlgebraicSpace B S hS U) (hU₂ : IsOpenSubspace B S hS U₂)
    (hX₁ : IsAlgebraicSpace B S hS X₁) (hX₂ : IsAlgebraicSpace B S hS X₂)
    (hV₁ : IsAlgebraicSpace B S hS V₁) (hV₂ : IsAlgebraicSpace B S hS V₂)
    (hU₁ : IsAlgebraicSpace B S hS U₁) (hE : IsAlgebraicSpace B S hS E)
    {π₁ : X₁ ⟶ Y} {π₂ : X₂ ⟶ Y} (hπ₂ : ValuativeCriterion.Existence π₂) {ι₁ : V₁ ⟶ X₁}
    (hι₁ : IsOpenImmersion B S hS ι₁) {ψ₁ : V₁ ⟶ U} {j : U₁ ⟶ V₁}
    (hj : IsOpenImmersion B S hS j) {ι₂ : V₂ ⟶ X₂} (hι₂ : IsOpenImmersion B S hS ι₂)
    {ψ₂ : V₂ ⟶ U} (h₂ : ψ₂ ≫ p = ι₂ ≫ π₂) {e₂ : U₂.toFunctor ⟶ V₂} (he₂ : e₂ ≫ ψ₂ = U₂.ι)
    (Zs : Set (points B S hS U))
    (hV₂Z : (Set.range (pointsMap B S hS _ e₂))ᶜ ⊆ pointsMap B S hS V₂ ψ₂ ⁻¹' Zs)
    (Nset : Set (points B S hS X₁)) (hNo : IsOpen Nset)
    (hN₂ : Nset ∩ Set.range (pointsMap B S hS V₁ ι₁) ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι₁)))
    {jN : U₁ ⟶ (openSubspaceOfPoints B S hS X₁ Nset).toFunctor}
    (hjN : jN ≫ (openSubspaceOfPoints B S hS X₁ Nset).ι = j ≫ ι₁)
    {hN' : (openSubspaceOfPoints B S hS X₁ Nset).toFunctor ⟶ W₁} {a₁ : U ⟶ W₁} {g₁ : W₁ ⟶ Y}
    (hsq₁ : jN ≫ hN' = (j ≫ ψ₁) ≫ a₁)
    (hg₁ : hN' ≫ g₁ = (openSubspaceOfPoints B S hS X₁ Nset).ι ≫ π₁)
    {jN₂ : U₂.toFunctor ⟶ (openSubspaceOfPoints B S hS X₂
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ).toFunctor}
    (hjN₂ : jN₂ ≫ (openSubspaceOfPoints B S hS X₂
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ).ι = e₂ ≫ ι₂)
    {hN₂' : (openSubspaceOfPoints B S hS X₂
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ).toFunctor ⟶ W₂}
    {a₂ : U ⟶ W₂} {g₂ : W₂ ⟶ Y} (hsq₂ : jN₂ ≫ hN₂' = (e₂ ≫ ψ₂) ≫ a₂)
    (hg₂ : hN₂' ≫ g₂ = (openSubspaceOfPoints B S hS X₂
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ).ι ≫ π₂)
    (ha₂ : a₂ ≫ g₂ = p)
    {t : E ⟶ X₂} (ht : IsFlat B S hS t) {r : E ⟶ X₁} (hr : r ≫ π₁ = t ≫ π₂)
    (hrN : Set.range (pointsMap B S hS E r) ⊆ Nset)
    (hcl : closure (pointsMap B S hS V₂ ι₂ '' (pointsMap B S hS V₂ ψ₂ ⁻¹' Zs)) ⊆
      Set.range (pointsMap B S hS E t))
    (hfac : ∀ (T' : BigFppfOver B S hS) (s : yoneda.obj T' ⟶ E) (v : yoneda.obj T' ⟶ V₂),
      s ≫ t = v ≫ ι₂ → ∃ v₁ : yoneda.obj T' ⟶ V₁, v₁ ≫ ι₁ = s ≫ r ∧ v₁ ≫ ψ₁ = v ≫ ψ₂)
    {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
    (γ : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U)
    (σ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ Y)
    (hγσ : γ ≫ p = yoneda.map q.fracHom ≫ σ)
    (hγ : Set.range (pointsMap B S hS _ γ) ⊆ Set.range (pointsMap B S hS _ U₂.ι)) :
    ∃ e : q.DominatingExtension,
      (∃ h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₁,
        yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ a₁ ∧
          h ≫ g₁ = yoneda.map e.specialOver ≫ σ) ∨
      (∃ h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₂,
        yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ a₂ ∧
          h ≫ g₂ = yoneda.map e.specialOver ≫ σ) := by
  obtain ⟨γ₂, hγ₂⟩ := (factorsThrough_openSubspace_iff_points B S hS hU
    (isAlgebraicSpace_yoneda B S hS _) U₂ hU₂ γ).2 hγ
  obtain ⟨e, φ, hφgen, hφsp⟩ := exists_dominatingExtension_lift_of_existence q π₂ hπ₂
    (γ₂ ≫ e₂ ≫ ι₂) σ (by
      rw [← hγσ, ← hγ₂, ← he₂]
      simp only [Category.assoc, h₂])
  by_cases hN : pointsMap B S hS _ φ e.square.closedPoint ∈
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ
  · obtain ⟨h, hh₁, hh₂⟩ := exists_comp_eq_of_range_subset_openSubspaceOfPoints hX₂
      isClosed_closure.isOpen_compl hg₂ jN₂ φ
      (e.square.range_subset_of_closedPoint_mem φ isClosed_closure.isOpen_compl hN)
      (yoneda.map e.square.fracHom) (yoneda.map e.genericOver ≫ γ₂)
      (by rw [hφgen, hjN₂, Category.assoc])
    exact ⟨e, Or.inr ⟨h, by rw [hh₁, hsq₂, he₂, ← hγ₂]; simp only [Category.assoc],
      hh₂.trans hφsp⟩⟩
  by_cases hV : pointsMap B S hS _ φ e.square.closedPoint ∈ Set.range (pointsMap B S hS V₂ ι₂)
  · obtain ⟨h, hh₁, hh₂⟩ := exists_comp_eq_of_closedPoint_mem_range hX₂ hV₂ hι₂ h₂ ha₂ e.square φ hV
      (yoneda.map e.genericOver ≫ γ₂) (by rw [hφgen, Category.assoc])
    exact ⟨e, Or.inr ⟨h, by rw [hh₁, reassoc_of% he₂, ← hγ₂]; simp only [Category.assoc],
      hh₂.trans hφsp⟩⟩
  obtain ⟨e', h, hgen, hsp⟩ := exists_lift_of_isFlat e.square hX₁ hX₂ hV₁ hU₁ hE hι₁ hj he₂
    Nset hNo hN₂ hjN hsq₁ hg₁ ht hr hrN hfac φ (yoneda.map e.genericOver ≫ γ₂)
    (by rw [hφgen, Category.assoc])
    (hcl (closure_mono (Set.image_mono hV₂Z) (Set.not_notMem.1 hN)))
  refine ⟨e.trans e', Or.inl ⟨h, hgen.trans ?_, hsp.trans ?_⟩⟩
  · change _ = yoneda.map (e'.genericOver ≫ e.genericOver) ≫ γ ≫ a₁
    simp only [Functor.map_comp, ← hγ₂, Category.assoc]
  · change _ = yoneda.map (e'.specialOver ≫ e.specialOver) ≫ σ
    rw [Functor.map_comp, Category.assoc, hφsp]

/-- Let `(U₂ ⊆ U, f = j ≫ ψ₁ : U₁ ⟶ U)` be an elementary distinguished square, let `W₁` and `W₂` be
glued from `U` and open subspaces `N ⊆ X₁` and `N₂ ⊆ X₂` along `U₁` and `U₂`, and let the flat `t :
E ⟶ X₂` cover the closure of `ψ₂⁻¹ (U ∖ U₂)`.  Then every `γ : Spec K ⟶ U` which is compatible with
`σ : Spec A ⟶ Y` extends, after a dominating extension, to `Spec A ⟶ W₁` or to `Spec A ⟶ W₂` over
`σ`. -/
theorem exists_lift_of_isElementaryDistinguishedSquare {U₂ : Subfunctor U}
    {X₂ V₂ E W₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hU : IsAlgebraicSpace B S hS U) (hU₂ : IsOpenSubspace B S hS U₂)
    (hX₁ : IsAlgebraicSpace B S hS X₁) (hX₂ : IsAlgebraicSpace B S hS X₂)
    (hV₁ : IsAlgebraicSpace B S hS V₁) (hV₂ : IsAlgebraicSpace B S hS V₂)
    (hU₁ : IsAlgebraicSpace B S hS U₁) (hE : IsAlgebraicSpace B S hS E)
    {π₁ : X₁ ⟶ Y} {π₂ : X₂ ⟶ Y} (hπ₁ : ValuativeCriterion.Existence π₁)
    (hπ₂ : ValuativeCriterion.Existence π₂) {ι₁ : V₁ ⟶ X₁}
    (hι₁ : IsOpenImmersion B S hS ι₁) {ψ₁ : V₁ ⟶ U} (h₁ : ψ₁ ≫ p = ι₁ ≫ π₁) {j : U₁ ⟶ V₁}
    (hj : IsOpenImmersion B S hS j) {ι₂ : V₂ ⟶ X₂} (hι₂ : IsOpenImmersion B S hS ι₂)
    {ψ₂ : V₂ ⟶ U} (h₂ : ψ₂ ≫ p = ι₂ ≫ π₂) {e₂ : U₂.toFunctor ⟶ V₂} (he₂ : e₂ ≫ ψ₂ = U₂.ι)
    (hZs : IsClosed (Set.range (pointsMap B S hS _ U₂.ι))ᶜ)
    (hiso : IsIso ((reducedClosedSubspace B S hS U hU _ hZs).fromPreimage (j ≫ ψ₁)))
    (hV₂Z : (Set.range (pointsMap B S hS _ e₂))ᶜ ⊆
      pointsMap B S hS V₂ ψ₂ ⁻¹' (Set.range (pointsMap B S hS _ U₂.ι))ᶜ)
    (Nset : Set (points B S hS X₁)) (hNo : IsOpen Nset)
    (hN₂ : Nset ∩ Set.range (pointsMap B S hS V₁ ι₁) ⊆ Set.range (pointsMap B S hS U₁ (j ≫ ι₁)))
    (hN₃ : closure (pointsMap B S hS U₁ (j ≫ ι₁) ''
      (pointsMap B S hS U₁ (j ≫ ψ₁) ⁻¹' (Set.range (pointsMap B S hS _ U₂.ι))ᶜ)) ⊆ Nset)
    {jN : U₁ ⟶ (openSubspaceOfPoints B S hS X₁ Nset).toFunctor}
    (hjN : jN ≫ (openSubspaceOfPoints B S hS X₁ Nset).ι = j ≫ ι₁)
    {hN' : (openSubspaceOfPoints B S hS X₁ Nset).toFunctor ⟶ W₁} {a₁ : U ⟶ W₁} {g₁ : W₁ ⟶ Y}
    (hsq₁ : jN ≫ hN' = (j ≫ ψ₁) ≫ a₁)
    (hg₁ : hN' ≫ g₁ = (openSubspaceOfPoints B S hS X₁ Nset).ι ≫ π₁)
    {jN₂ : U₂.toFunctor ⟶ (openSubspaceOfPoints B S hS X₂
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ).toFunctor}
    (hjN₂ : jN₂ ≫ (openSubspaceOfPoints B S hS X₂
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ).ι = e₂ ≫ ι₂)
    {hN₂' : (openSubspaceOfPoints B S hS X₂
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ).toFunctor ⟶ W₂}
    {a₂ : U ⟶ W₂} {g₂ : W₂ ⟶ Y} (hsq₂ : jN₂ ≫ hN₂' = (e₂ ≫ ψ₂) ≫ a₂)
    (hg₂ : hN₂' ≫ g₂ = (openSubspaceOfPoints B S hS X₂
      (closure (pointsMap B S hS V₂ ι₂ '' (Set.range (pointsMap B S hS _ e₂))ᶜ))ᶜ).ι ≫ π₂)
    (ha₂ : a₂ ≫ g₂ = p)
    {t : E ⟶ X₂} (ht : IsFlat B S hS t) {r : E ⟶ X₁} (hr : r ≫ π₁ = t ≫ π₂)
    (hrN : Set.range (pointsMap B S hS E r) ⊆ Nset)
    (hcl : closure (pointsMap B S hS V₂ ι₂ ''
      (pointsMap B S hS V₂ ψ₂ ⁻¹' (Set.range (pointsMap B S hS _ U₂.ι))ᶜ)) ⊆
      Set.range (pointsMap B S hS E t))
    (hfac : ∀ (T' : BigFppfOver B S hS) (s : yoneda.obj T' ⟶ E) (v : yoneda.obj T' ⟶ V₂),
      s ≫ t = v ≫ ι₂ → ∃ v₁ : yoneda.obj T' ⟶ V₁, v₁ ≫ ι₁ = s ≫ r ∧ v₁ ≫ ψ₁ = v ≫ ψ₂)
    {X₀ Y₀ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f₀ : X₀ ⟶ Y₀} (q : ValuativeSquare f₀)
    (γ : yoneda.obj (siteObject B S hS q.field_mem
      (Spec.map (CommRingCat.ofHom (algebraMap q.R q.K)) ≫ q.base)) ⟶ U)
    (σ : yoneda.obj (siteObject B S hS q.ring_mem q.base) ⟶ Y)
    (hγσ : γ ≫ p = yoneda.map q.fracHom ≫ σ) :
    ∃ e : q.DominatingExtension,
      (∃ h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₁,
        yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ a₁ ∧
          h ≫ g₁ = yoneda.map e.specialOver ≫ σ) ∨
      (∃ h : yoneda.obj (siteObject B S hS e.square.ring_mem e.square.base) ⟶ W₂,
        yoneda.map e.square.fracHom ≫ h = yoneda.map e.genericOver ≫ γ ≫ a₂ ∧
          h ≫ g₂ = yoneda.map e.specialOver ≫ σ) := by
  by_cases hγ : Set.range (pointsMap B S hS _ γ) ⊆ Set.range (pointsMap B S hS _ U₂.ι)
  · exact exists_lift_of_range_subset_openSubspace hU hU₂ hX₁ hX₂ hV₁ hV₂ hU₁ hE hπ₂ hι₁ hj hι₂
      h₂ he₂ _ hV₂Z Nset hNo hN₂ hjN hsq₁ hg₁ hjN₂ hsq₂ hg₂ ha₂ ht hr hrN hcl hfac q γ σ hγσ hγ
  · obtain ⟨_, ⟨x, rfl⟩, hx⟩ := Set.not_subset.1 hγ
    have hsub := q.subsingleton_points_generic
    obtain ⟨e, h, hh₁, hh₂⟩ := exists_lift_of_range_subset_closedSet hU hπ₁ h₁ _ hZs hiso Nset
      hNo hX₁ hN₃ hjN hsq₁ hg₁ q γ σ hγσ (by
        rintro _ ⟨y, rfl⟩
        rw [Subsingleton.elim y x]
        exact hx)
    exact ⟨e, Or.inl ⟨h, hh₁, hh₂⟩⟩

end ValuativeSquare

end AlgebraicGeometry.Space
