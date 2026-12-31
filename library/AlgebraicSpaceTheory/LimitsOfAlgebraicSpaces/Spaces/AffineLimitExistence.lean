/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineLimitExistence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete

/-!
# The limit of algebraic spaces with affine transition morphisms

## Main results

* `AlgebraicGeometry.Space.relativelyRepresentable_limitπ_of_limitInSite`: the projections from the
  limit are representable.
* `AlgebraicGeometry.Space.isAlgebraicSpace_limit_of_isSiteSmall`: the limit is an algebraic space.

## References

* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 025Y](https://stacks.math.columbia.edu/tag/025Y)
* [Stacks Project, Tag 02WY](https://stacks.math.columbia.edu/tag/02WY)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace AlgebraicGeometry

/-! ### The size of a slice of an index category -/

section SliceSize

variable {J : Type u} [Category.{u} J]

/-- There are at most as many morphisms between two objects over `i` as between their sources. -/
private theorem mk_slice_hom_le {i : J} (a b : Over i) : #(a ⟶ b) ≤ #(a.left ⟶ b.left) :=
  Cardinal.mk_le_of_injective (f := fun φ : a ⟶ b ↦ φ.left)
    fun _ _ h ↦ Over.OverMorphism.ext h

/-- If a category has fewer objects than the cofinality of `κ`, and fewer morphisms between any
two, then there are fewer objects over an object over `i₀` than this cofinality. -/
private theorem mk_over_over_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ.ord.cof) (hJ : #J < κ.ord.cof)
    (hhom : ∀ i j : J, #(i ⟶ j) < κ.ord.cof) {i₀ : J} (k : Over i₀) : #(Over k) < κ.ord.cof :=
  mk_over_lt hκ (mk_over_lt hκ hJ hhom i₀)
    (fun a b ↦ (mk_slice_hom_le a b).trans_lt (hhom a.left b.left)) k

end SliceSize

/-! ### Limits of schemes affine over a scheme of the site -/

section AffineOver

variable {J : Type u} [Category.{u} J] [IsCofiltered J] {B : BigFppfSite.{u}} {S : Scheme.{u}}
  {hS : B.Contains S} {W : J ⥤ BigFppfOver B S hS} {Z : BigFppfOver B S hS} (ρ : ∀ k, W.obj k ⟶ Z)
  (hρ : ∀ {k l : J} (f : k ⟶ l), W.map f ≫ ρ l = ρ k)

include hρ in
/-- The schemes of a cofiltered system affine over `Z` have a limit. -/
private theorem hasLimit_underlyingDiagram_of_isAffineHom
    (h : ∀ k, _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map (ρ k))) :
    HasLimit (underlyingDiagram W) :=
  CofilteredLimit.hasLimit_of_isAffineHom_of_isCofiltered
    (F := underlyingDiagram W) (fun k ↦ (BigFppfOver.toScheme B S hS).map (ρ k))
    fun f ↦ by rw [← hρ f]; exact ((BigFppfOver.toScheme B S hS).map_comp _ _).symm

include hρ in
/-- The preimage of an affine open of `Z` in the limit of a system of schemes affine over `Z` and
of size at most `ν` has size at most `max ℵ₀ (#(Over k₀) * ν)`. -/
private theorem size_preimage_le
    (h : ∀ k, _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map (ρ k)))
    {ν : Cardinal.{u}} (hν : ∀ k, ((underlyingDiagram W).obj k).size ≤ ν)
    {c : Cone (underlyingDiagram W)} (hc : IsLimit c) (k₀ : J)
    {U : ((BigFppfOver.toScheme B S hS).obj Z).Opens} (hU : IsAffineOpen U) :
    (↑(c.π.app k₀ ⁻¹ᵁ ((BigFppfOver.toScheme B S hS).map (ρ k₀) ⁻¹ᵁ U)) : Scheme.{u}).size
      ≤ max ℵ₀ (#(Over k₀) * ν) := by
  let R := underlyingDiagram W
  let V : (R.obj k₀).Opens := (BigFppfOver.toScheme B S hS).map (ρ k₀) ⁻¹ᵁ U
  have haff (j : Over k₀) : IsAffine ((opensDiagram R k₀ V).obj j) := by
    have hj : R.map j.hom ⁻¹ᵁ V = (BigFppfOver.toScheme B S hS).map (ρ j.left) ⁻¹ᵁ U := by
      rw [← hρ j.hom, Functor.map_comp]
      exact (Scheme.Hom.comp_preimage _ _ _).symm
    change IsAffineOpen (R.map j.hom ⁻¹ᵁ V)
    rw [hj]
    exact hU.preimage ((BigFppfOver.toScheme B S hS).map (ρ j.left))
  have := Scheme.size_le_of_isLimit_of_isAffine _ haff
    (fun j ↦ (Scheme.size_coe_opens_le (R.obj j.left) (R.map j.hom ⁻¹ᵁ V)).trans (hν j.left))
    (isLimitOpensCone R c hc k₀ V)
  rwa [opensCone_pt] at this

include hρ in
/-- The limit of a system of schemes affine over `Z` is in the site if there are fewer objects over
some `k₀` than the cutoff and the sizes of the schemes have a bound below the cutoff. -/
private theorem limitInSite_of_isAffineHom
    (h : ∀ k, _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map (ρ k)))
    (k₀ : J) (hk₀ : #(Over k₀) < B.cutoff) {ν : Cardinal.{u}} (hνB : ν < B.cutoff)
    (hν : ∀ k, ((underlyingDiagram W).obj k).size ≤ ν) : BigFppfOver.LimitInSite W := by
  intro c hc
  let p := c.π.app k₀ ≫ (BigFppfOver.toScheme B S hS).map (ρ k₀)
  have hcov : ⨆ U : ((BigFppfOver.toScheme B S hS).obj Z).affineOpens,
      c.π.app k₀ ⁻¹ᵁ ((BigFppfOver.toScheme B S hS).map (ρ k₀) ⁻¹ᵁ U.1) = ⊤ :=
    p.iSup_preimage_eq_top (iSup_affineOpens_eq_top _)
  have : Nonempty ((BigFppfOver.toScheme B S hS).obj Z).affineOpens := ⟨⟨⊥, isAffineOpen_bot _⟩⟩
  refine (Scheme.size_le_of_iSup_eq_top _ hcov).trans_lt (max_lt
    (((BigFppfOver.toScheme B S hS).obj Z).mk_affineOpens_le_size.trans_lt Z.left.property)
    ((ciSup_le' fun U ↦ size_preimage_le ρ hρ h hν hc k₀ U.2).trans_lt ?_))
  exact max_lt B.aleph0_lt_cutoff (Cardinal.mul_lt_of_lt B.aleph0_lt_cutoff.le hk₀ hνB)

end AffineOver

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

section Limits

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
variable (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

omit [IsCofiltered I] in
/-- A system of schemes that represents the base changes along `g : Z ⟶ D i₀` is affine over `Z`. -/
private theorem exists_isPullback_of_iso
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) (i₀ : I)
    {Z : BigFppfOver B S hS} (g : yoneda.obj Z ⟶ D.obj i₀) {W : Over i₀ ⥤ BigFppfOver B S hS}
    (e : W ⋙ yoneda ≅ (Over.post (X := i₀) D ⋙ Over.pullback g) ⋙ Over.forget (yoneda.obj Z)) :
    ∃ ρ : ∀ k, W.obj k ⟶ Z, (∀ {k l : Over i₀} (f : k ⟶ l), W.map f ≫ ρ l = ρ k) ∧
      (∀ k, _root_.AlgebraicGeometry.IsAffineHom ((BigFppfOver.toScheme B S hS).map (ρ k))) ∧
      ∀ k, IsPullback (e.hom.app k ≫ pullback.fst (D.map k.hom) g) (yoneda.map (ρ k))
        (D.map k.hom) g := by
  let πE (k : Over i₀) := ((Over.post (X := i₀) D ⋙ Over.pullback g).obj k).hom
  have hπ (k : Over i₀) : yoneda.map (yoneda.preimage (e.hom.app k ≫ πE k)) =
      e.hom.app k ≫ pullback.snd (D.map k.hom) g := yoneda.map_preimage _
  have hsq (k : Over i₀) : IsPullback (e.hom.app k ≫ pullback.fst (D.map k.hom) g)
      (yoneda.map (yoneda.preimage (e.hom.app k ≫ πE k))) (D.map k.hom) g :=
    IsPullback.of_iso_pullback ⟨by rw [hπ k]; simp [pullback.condition]⟩ (e.app k) rfl (hπ k).symm
  refine ⟨fun k ↦ yoneda.preimage (e.hom.app k ≫ πE k), fun f ↦ yoneda.map_injective ?_,
    fun k ↦ ?_, hsq⟩
  · simp only [πE, Functor.map_comp, Functor.map_preimage]
    rw [← Over.w ((Over.post (X := i₀) D ⋙ Over.pullback g).map f)]
    exact e.hom.naturality_assoc f _
  · exact (presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS
      (hD k.left) (hD i₀) (hAffine k.hom)).2.property g _ _ (hsq k)

/-- The projection from the limit to `D i₀` is representable if the limits of the systems of
schemes that represent its base changes are in the site. -/
theorem relativelyRepresentable_limitπ_of_limitInSite (i₀ : I)
    (hconv : ∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ D.obj i₀)
      (W : Over i₀ ⥤ BigFppfOver B S hS),
      (W ⋙ yoneda ≅ (Over.post (X := i₀) D ⋙ Over.pullback g) ⋙
        Over.forget (yoneda.obj Z)) → BigFppfOver.LimitInSite W)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) :
    yoneda.relativelyRepresentable (limit.π D i₀) := by
  intro Z g
  let E := (Over.post (X := i₀) D ⋙ Over.pullback g) ⋙ Over.forget (yoneda.obj Z)
  have hess (k : Over i₀) : (yoneda (C := BigFppfOver B S hS)).essImage (E.obj k) :=
    have h := (presheaf_isAffineHom_of_isAffineHom_of_isAlgebraicSpace B S hS
      (hD k.left) (hD i₀) (hAffine k.hom)).2
    ⟨h.rep.pullback g, ⟨(h.rep.isPullback g).isoPullback⟩⟩
  let W := Functor.essImage.liftFunctor E (yoneda (C := BigFppfOver B S hS)) hess
  let e₀ : W ⋙ yoneda ≅ E := Functor.essImage.liftFunctorCompIso E yoneda hess
  obtain ⟨ρ, hρ, hρaff, -⟩ := exists_isPullback_of_iso B S hS D hD hAffine i₀ g e₀
  have := hasLimit_underlyingDiagram_of_isAffineHom ρ hρ hρaff
  have := BigFppfOver.hasLimit_of_limitInSite W (hconv Z g W e₀)
  have hy : IsLimit ((Cone.postcompose e₀.hom).obj (yoneda.mapCone (limit.cone W))) :=
    (IsLimit.postcomposeHomEquiv e₀ (yoneda.mapCone (limit.cone W))).symm
      (isLimitOfPreserves yoneda (limit.isLimit W))
  let e : yoneda.obj (limit W) ≅ pullback (limit.π D i₀) g :=
    hy.conePointUniqueUpToIso (isLimitPullbackLimitOverPost B S hS D i₀ g)
  exact ⟨limit W, yoneda.preimage (e.hom ≫ pullback.snd _ _), e.hom ≫ pullback.fst _ _,
    IsPullback.of_iso_pullback ⟨by rw [Functor.map_preimage]; simp [pullback.condition]⟩ e rfl
      (by rw [Functor.map_preimage])⟩

/-- The projections from the limit are representable, if the system is small for the site. -/
theorem relativelyRepresentable_limitπ_of_isSiteSmall (hb : IsSiteSmall B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) (i₀ : I) :
    yoneda.relativelyRepresentable (limit.π D i₀) := by
  refine relativelyRepresentable_limitπ_of_limitInSite B S hS D i₀ (fun Z g W e ↦ ?_) hD hAffine
  obtain ⟨ρ, hρ, hρaff, hsq⟩ := exists_isPullback_of_iso B S hS D hD hAffine i₀ g e
  rcases hb with ⟨hSize, hHomSize⟩ | hmono
  · have hJ := mk_over_lt B.aleph0_lt_cutoff_cof hSize hHomSize i₀
    exact limitInSite_of_isAffineHom ρ hρ hρaff (Over.mk (𝟙 i₀))
      ((mk_over_over_lt B.aleph0_lt_cutoff_cof hSize hHomSize _).trans_le (Ordinal.cof_ord_le _))
      (Cardinal.iSup_lt_of_lt_cof_ord hJ fun k ↦ (W.obj k).left.property)
      fun k ↦ le_ciSup Cardinal.bddAbove_of_small k
  · refine BigFppfOver.limitInSite_of_mono ρ hρ fun k ↦ ?_
    have : Mono (ρ k) := yoneda.mono_of_mono_map ((hsq k).mono_snd_of_mono (hmono k.hom))
    infer_instance

/-- The projections from the limit are representable, if the index has fewer objects than the
cofinality of the cutoff, and fewer morphisms between any two. -/
theorem relativelyRepresentable_limitπ (hSize : #I < B.cutoff.ord.cof)
    (hHomSize : ∀ i j : I, #(i ⟶ j) < B.cutoff.ord.cof)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) (i₀ : I) :
    yoneda.relativelyRepresentable (limit.π D i₀) :=
  relativelyRepresentable_limitπ_of_isSiteSmall B S hS D (.of_lt_cof hSize hHomSize) hD hAffine i₀

/-- A cofiltered limit of algebraic spaces with affine transition morphisms is an algebraic space,
if the system is small for the site. -/
@[stacks 07SF "existence"]
theorem isAlgebraicSpace_limit_of_isSiteSmall (hb : IsSiteSmall B S hS D)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) :
    IsAlgebraicSpace B S hS (limit D) := by
  obtain ⟨i₀⟩ := IsCofiltered.nonempty (C := I)
  exact isAlgebraicSpace_of_relativelyRepresentable B S hS _
    (relativelyRepresentable_limitπ_of_isSiteSmall B S hS D hb hD hAffine i₀) (hD i₀)

/-- A cofiltered limit of algebraic spaces with affine transition morphisms is an algebraic space,
if the index has fewer objects than the cofinality of the cutoff, and fewer morphisms between any
two. -/
@[stacks 07SF "existence"]
theorem isAlgebraicSpace_limit (hSize : #I < B.cutoff.ord.cof)
    (hHomSize : ∀ i j : I, #(i ⟶ j) < B.cutoff.ord.cof)
    (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f)) :
    IsAlgebraicSpace B S hS (limit D) :=
  isAlgebraicSpace_limit_of_isSiteSmall B S hS D (.of_lt_cof hSize hHomSize) hD hAffine

end Limits

end Space

end AlgebraicGeometry
