/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ConditionComparisons.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Conditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparated

/-!
# Comparisons between the conditions on an algebraic space

Stacks 03JX lists nine conditions `(α)` to `(ι)` on an algebraic space `X` over a scheme `S`
and relates them by a diagram of implications; Stacks 03KE asserts that seven of them are
Zariski local, that is, that `X` satisfies the condition as soon as it has a Zariski open
covering by open subspaces which do. The conditions themselves are collected in
`AlgebraicSpaceTheory.DecentAlgebraicSpaces.Conditions`; this file proves comparisons
between them.

## Main results

Implications of the diagram of Stacks 03JX:

* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme`: `(ι) ⇒ (η)`.
* `AlgebraicGeometry.Space.isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated`:
  `(η) ⇒ (ζ)`.
* `AlgebraicGeometry.Space.hasFiniteChartFibersAtEveryPoint_of_hasFiniteChartAndRelationFibers`:
  `(γ) ⇒ (α)`.

Zariski locality, from Stacks 03KE:

* `AlgebraicGeometry.Space.isAbsolutelyZariskiLocallyQuasiSeparated_of_isZariskiCover`: the
  case `(ζ)`.

Along the way:

* `AlgebraicGeometry.Space.exists_affine_etale_chart_of_point`: every point of an algebraic
  space over `S` is the image of a point of an affine étale chart of it.

## References

* [Stacks Project, Tag 03H5](https://stacks.math.columbia.edu/tag/03H5)
* [Stacks Project, Tag 03JH](https://stacks.math.columbia.edu/tag/03JH)
* [Stacks Project, Tag 03JU](https://stacks.math.columbia.edu/tag/03JU)
* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03KE](https://stacks.math.columbia.edu/tag/03KE)
* [Stacks Project, Tag 07S4](https://stacks.math.columbia.edu/tag/07S4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u u₁ u₂ u₃

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### The conditions `(ι)`, `(θ)`, `(η)` and `(ζ)` -/

variable (hZ : B.Contains (⊤_ Scheme.{u}))

/-- Condition `(η)` implies condition `(ζ)`: a quasi-separated algebraic space is Zariski
locally quasi-separated. -/
@[stacks 03JX "(eta) implies (zeta)", stacks 03DY "part (2): Zariski locally quasi-separated"]
theorem isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated
    (hX : IsAlgebraicSpace B S hS X) (h : IsAbsolutelyQuasiSeparated B S hS hZ X) :
    IsAbsolutelyZariskiLocallyQuasiSeparated B S hS hZ X := by
  have halg : IsAlgebraicSpace B (⊤_ Scheme.{u}) hZ (viewOverIntegers B S hS hZ X) :=
    isAlgebraicSpace_relocalize B ⟨S, hS⟩ ⟨⊤_ Scheme.{u}, hZ⟩ ⟨terminal.from S⟩ X hX
  exact ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top halg, fun _ ↦
    isQuasiSeparatedOver_of_iso B (⊤_ Scheme.{u}) hZ
      (asIso (Subfunctor.ι (⊤ : Subfunctor (viewOverIntegers B S hS hZ X)))).symm h⟩

/-- An isomorphism of presheaves on the site has every property pulled back from a property
of schemes which respects isomorphisms and holds for the identities. -/
private theorem presheaf_inverseImage_of_isIso (P : MorphismProperty Scheme.{u})
    (hiso : P.RespectsIso) (hid : ∀ T : Scheme.{u}, P (𝟙 T))
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : F ⟶ G) (hf : IsIso f) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage P
      (BigFppfOver.toScheme B S hS))) f := by
  have _ : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  have _ : (MorphismProperty.inverseImage P
      (BigFppfOver.toScheme B S hS)).ContainsIdentities :=
    ⟨fun T ↦ by
      change P ((BigFppfOver.toScheme B S hS).map (𝟙 T))
      rw [CategoryTheory.Functor.map_id]
      exact hid _⟩
  exact MorphismProperty.presheaf_of_isIso _ f

/-- Condition `(ι)` implies condition `(η)`: an algebraic space which is a quasi-separated
scheme is a quasi-separated algebraic space. -/
@[stacks 03JX "(iota) implies (eta)"]
theorem isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme
    (h : IsQuasiSeparatedScheme B S hS X) : IsAbsolutelyQuasiSeparated B S hS hZ X := by
  obtain ⟨U, hU, ⟨hrep⟩⟩ := h
  let e : yoneda.obj U ≅ X := Functor.representableByEquiv hrep
  have hX : IsAlgebraicSpace B S hS X :=
    (isAlgebraicSpace_yoneda B S hS U).of_iso e
  refine isQuasiSeparated_of_etaleAtlas_quasiCompact_projection B S hS hZ X hX
    ⟨U, e.hom, hU, ?_, ?_, Or.inl ?_⟩
  · exact presheaf_inverseImage_of_isIso B S hS
      (@AlgebraicGeometry.Surjective.{u} : MorphismProperty Scheme.{u})
      MorphismProperty.IsStableUnderBaseChange.respectsIso (fun _ ↦ inferInstance) e.hom
      inferInstance
  · exact presheaf_inverseImage_of_isIso B S hS
      (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
      MorphismProperty.IsStableUnderBaseChange.respectsIso (fun _ ↦ inferInstance) e.hom
      inferInstance
  · exact presheaf_inverseImage_of_isIso B S hS
      (@AlgebraicGeometry.QuasiCompact.{u} : MorphismProperty Scheme.{u})
      MorphismProperty.IsStableUnderBaseChange.respectsIso (fun _ ↦ inferInstance)
      (pullback.fst e.hom e.hom) inferInstance

/-! ### The conditions `(α)`, `(β)` and `(γ)` -/

/-- Condition `(γ)` implies condition `(α)`: if every affine étale chart has finite fibres
together with its self-intersection, then every affine étale chart has finite fibres. -/
@[stacks 03JX "(gamma) implies (alpha)"]
theorem hasFiniteChartFibersAtEveryPoint_of_hasFiniteChartAndRelationFibers
    (h : HasFiniteChartAndRelationFibersAtEveryPoint B S hS X) :
    HasFiniteChartFibersAtEveryPoint B S hS X :=
  fun x U hU φ hφ ↦ (h x U hU φ hφ).1

/-- Every point of an algebraic space over `S` is the image of a point of an affine étale
chart of it. -/
theorem exists_affine_etale_chart_of_point (hX : IsAlgebraicSpace B S hS X)
    (x : points B S hS X) :
    ∃ (V : BigFppfOver B S hS) (ψ : yoneda.obj V ⟶ X) (y : points B S hS (yoneda.obj V)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) ψ ∧
      pointsMap B S hS (yoneda.obj V) ψ y = x := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hX.exists_atlas
  obtain ⟨q, hq⟩ := (surjective_iff_surjective_pointsMap B S hS X hX U a).mp haSurj x
  obtain ⟨-, ⟨V₀, hV₀, rfl⟩, hmem, -⟩ :=
    ((BigFppfOver.toScheme B S hS).obj U).isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (pointsToScheme B S hS U q)) isOpen_univ
  obtain ⟨V, j, hjOpen, hjRange, hVaff⟩ :=
    BigFppfOver.exists_affineOpen_restrict B S hS U ⟨V₀, hV₀⟩
  obtain ⟨y, hy⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS j q
    (by rw [hjRange]; exact hmem)
  have _ : AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map j) := hjOpen
  refine ⟨V, yoneda.map j ≫ a, y, hVaff,
    etale_comp_of_scheme B S hS j a inferInstance haEtale, ?_⟩
  rw [pointsMap_comp_apply, hy, hq]

/-! ### Zariski locality -/

section Relocalize

variable {C : Type u₁} [Category.{u} C]

/-- A section of a presheaf is locally in the image of a morphism descended from a
coproduct exactly when it is locally in the image of one of the members. -/
private theorem imageSieve_sigmaDesc_iff {I : Type u} {F : I → Cᵒᵖ ⥤ Type u}
    {G : Cᵒᵖ ⥤ Type u} (f : ∀ i, F i ⟶ G) {A T : C} (x : G.obj (Opposite.op A))
    (g : T ⟶ A) :
    Presheaf.imageSieve (Sigma.desc f) x g ↔
      ∃ i, ∃ y : (F i).obj (Opposite.op T), (f i).app _ y = G.map g.op x := by
  constructor
  · rintro ⟨y, hy⟩
    obtain ⟨⟨i⟩, z, rfl⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation Cᵒᵖ (Type u)).obj (Opposite.op T))
        (colimit.isColimit (Discrete.functor F))) y
    change (Sigma.desc f).app _ ((Sigma.ι F i).app _ z) = _ at hy
    exact ⟨i, z, by
      simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_comp_desc] using hy⟩
  · rintro ⟨i, y, hy⟩
    exact ⟨(Sigma.ι F i).app _ y, by
      simpa only [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, Sigma.ι_comp_desc] using hy⟩

/-- Local surjectivity of a jointly descended family is inherited by the relocalization of
the family along a morphism of the base. -/
private theorem relocalize_sigmaDesc_isLocallySurjective (J : GrothendieckTopology C)
    {V W : C} (f : V ⟶ W) {I : Type u} {F : I → (Over V)ᵒᵖ ⥤ Type u}
    {G : (Over V)ᵒᵖ ⥤ Type u} (α : ∀ i, F i ⟶ G)
    (hα : Presheaf.IsLocallySurjective (J.over V) (Sigma.desc α)) :
    Presheaf.IsLocallySurjective (J.over W)
      (Sigma.desc fun i ↦ (OverShriek.relocalizePresheafFunctor f).map (α i)) := by
  constructor
  intro A p
  change {p : Σ ψ : A.left ⟶ V, G.obj (Opposite.op (Over.mk ψ)) // p.1 ≫ f = A.hom} at p
  change Sieve.overEquiv A _ ∈ J A.left
  have h := hα.imageSieve_mem p.val.2
  change Sieve.overEquiv (Over.mk p.val.1) _ ∈ J A.left at h
  refine J.superset_covering ?_ h
  intro T g hg
  rw [Sieve.overEquiv_iff] at hg ⊢
  obtain ⟨i, y, hy⟩ := (imageSieve_sigmaDesc_iff (C := Over V) (F := F) (G := G) α
    p.val.2 _).mp hg
  refine (imageSieve_sigmaDesc_iff (C := Over W)
      (F := fun i ↦ (OverShriek.relocalizePresheafFunctor f).obj (F i))
      (G := (OverShriek.relocalizePresheafFunctor f).obj G)
      (fun i ↦ (OverShriek.relocalizePresheafFunctor f).map (α i))
      (show ((OverShriek.relocalizePresheafFunctor f).obj G).obj (Opposite.op A) from p)
      _).mpr ⟨i, ⟨⟨g ≫ p.val.1, y⟩, ?_⟩, ?_⟩
  · change (g ≫ p.val.1) ≫ f = g ≫ A.hom
    rw [Category.assoc, p.property]
  · exact Subtype.ext (congrArg (Sigma.mk (g ≫ p.val.1)) hy)

/-- Local surjectivity passes to a two-step family: if a family is jointly locally
surjective and each of its members is covered by a family of its own, the composites are
jointly locally surjective. -/
private theorem sigmaDesc_comp_isLocallySurjective (J : GrothendieckTopology C) {I : Type u}
    {K : I → Type u} {F : I → Cᵒᵖ ⥤ Type u} {G : ∀ i, K i → Cᵒᵖ ⥤ Type u}
    {Y : Cᵒᵖ ⥤ Type u} (f : ∀ i, F i ⟶ Y) (g : ∀ i j, G i j ⟶ F i)
    (hf : Presheaf.IsLocallySurjective J (Sigma.desc f))
    (hg : ∀ i, Presheaf.IsLocallySurjective J (Sigma.desc (g i))) :
    Presheaf.IsLocallySurjective J
      (Sigma.desc fun p : Σ i, K i ↦ g p.1 p.2 ≫ f p.1) := by
  constructor
  intro A x
  apply J.transitive (hf.imageSieve_mem x)
  intro T t ht
  obtain ⟨i, y, hy⟩ := (imageSieve_sigmaDesc_iff f x t).mp ht
  refine J.superset_covering ?_ ((hg i).imageSieve_mem y)
  intro W w hw
  obtain ⟨j, z, hz⟩ := (imageSieve_sigmaDesc_iff (g i) y w).mp hw
  refine (imageSieve_sigmaDesc_iff _ x (w ≫ t)).mpr ⟨⟨i, j⟩, z, ?_⟩
  change (f i).app _ ((g i j).app _ z) = _
  rw [hz, NatTrans.naturality_apply, hy, op_comp, Y.map_comp_apply]

end Relocalize

/-- The lower-shriek extension of presheaves from the big fppf site of `S` to the big fppf
site of the terminal scheme, as a functor. -/
private noncomputable abbrev toIntegers :
    ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⥤ ((BigFppfOver B (⊤_ Scheme.{u}) hZ)ᵒᵖ ⥤ Type u) :=
  OverShriek.relocalizePresheafFunctor (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj hZ)

/-- The range of an open immersion with algebraic source is an open subspace. -/
private theorem isOpenSubspace_range_of_isOpenImmersion
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (p : F ⟶ G) [Mono p]
    (hF : IsAlgebraicSpace B S hS F) (hp : IsOpenImmersion B S hS p) :
    IsOpenSubspace B S hS (Subfunctor.range p) := by
  refine ⟨hF.of_iso (asIso (Subfunctor.toRange p)), ?_⟩
  have hfac : (asIso (Subfunctor.toRange p)).inv ≫ p = (Subfunctor.range p).ι :=
    (Iso.inv_comp_eq _).2 (Subfunctor.toRange_ι p).symm
  rw [← hfac]
  exact MorphismProperty.RespectsIso.precomp _ _ _ hp

/-- Condition `(ζ)` is Zariski local: an algebraic space with a Zariski open covering by open
subspaces which are Zariski locally quasi-separated is Zariski locally quasi-separated. -/
@[stacks 03KE "the case (zeta)"]
theorem isAbsolutelyZariskiLocallyQuasiSeparated_of_isZariskiCover
    (I : Type u) (Xᵢ : I → Subfunctor X) (hcover : IsZariskiCover B S hS I Xᵢ)
    (hζ : ∀ i : I, IsAbsolutelyZariskiLocallyQuasiSeparated B S hS hZ (Xᵢ i).toFunctor) :
    IsAbsolutelyZariskiLocallyQuasiSeparated B S hS hZ X := by
  classical
  have _ : MorphismProperty.RespectsIso
      (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u}) :=
    MorphismProperty.IsStableUnderBaseChange.respectsIso
  have _ : (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u} :
      MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ)).RespectsIso :=
    MorphismProperty.RespectsIso.inverseImage _ _
  have _ : (MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u} :
      MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ)).IsStableUnderComposition :=
    MorphismProperty.IsStableUnderComposition.inverseImage _
  have _ : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@AlgebraicGeometry.IsOpenImmersion.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ))).IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition _
  choose K U hU hq using hζ
  let ι₀ : ∀ i, viewOverIntegers B S hS hZ (Xᵢ i).toFunctor ⟶
      viewOverIntegers B S hS hZ X := fun i ↦ (toIntegers B S hS hZ).map (Xᵢ i).ι
  have hιOpen : ∀ i, IsOpenImmersion B (⊤_ Scheme.{u}) hZ (ι₀ i) := fun i ↦
    OverShriek.presheaf_map_relocalize _ (fun _ hk ↦ hk) (hcover.1 i).2
  have hfsurj : Presheaf.IsLocallySurjective (BigFppfOver.topology B (⊤_ Scheme.{u}) hZ)
      (Sigma.desc ι₀) :=
    relocalize_sigmaDesc_isLocallySurjective B.topology _ _ hcover.2
  set a := fun p : Σ i, K i ↦ (U p.1 p.2).ι ≫ ι₀ p.1 with ha
  have haOpen : ∀ p, IsOpenImmersion B (⊤_ Scheme.{u}) hZ (a p) := fun p ↦
    MorphismProperty.comp_mem _ _ _ ((hU p.1).1 p.2).2 (hιOpen p.1)
  have hamono : ∀ p, Mono (a p) := by
    intro p
    have hle : MorphismProperty.inverseImage (@AlgebraicGeometry.IsOpenImmersion.{u} :
        MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ) ≤
        MorphismProperty.monomorphisms (BigFppfOver B (⊤_ Scheme.{u}) hZ) := by
      intro A A' k hk
      have hmono : Mono ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).map k) :=
        AlgebraicGeometry.IsOpenImmersion.le_monomorphisms _ hk
      exact ⟨fun b c hbc ↦ Functor.map_injective (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ)
        ((cancel_mono ((BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).map k)).1
          (congrArg (fun m ↦ (BigFppfOver.toScheme B (⊤_ Scheme.{u}) hZ).map m) hbc))⟩
    exact MorphismProperty.presheaf_monomorphisms_le_monomorphisms _
      (MorphismProperty.relative_monotone hle _ (haOpen p))
  refine ⟨Σ i, K i, fun p ↦ Subfunctor.range (a p), ⟨fun p ↦ ?_, ?_⟩, fun p ↦ ?_⟩
  · have _ : Mono (a p) := hamono p
    exact isOpenSubspace_range_of_isOpenImmersion B (⊤_ Scheme.{u}) hZ (a p)
      ((hU p.1).1 p.2).1 (haOpen p)
  · have hstep := sigmaDesc_comp_isLocallySurjective
      (BigFppfOver.topology B (⊤_ Scheme.{u}) hZ) ι₀
      (fun i j ↦ (U i j).ι) hfsurj fun i ↦ (hU i).2
    constructor
    intro A x
    refine (BigFppfOver.topology B (⊤_ Scheme.{u}) hZ).superset_covering ?_
      (hstep.imageSieve_mem x)
    intro T t ht
    obtain ⟨p, y, hy⟩ := (imageSieve_sigmaDesc_iff a x t).mp ht
    exact (imageSieve_sigmaDesc_iff (fun p ↦ (Subfunctor.range (a p)).ι) x t).mpr
      ⟨p, (Subfunctor.toRange (a p)).app _ y, hy⟩
  · have _ : Mono (a p) := hamono p
    exact isQuasiSeparatedOver_of_iso B (⊤_ Scheme.{u}) hZ
      (asIso (Subfunctor.toRange (a p))) (hq p.1 p.2)

end AlgebraicGeometry.Space

end
