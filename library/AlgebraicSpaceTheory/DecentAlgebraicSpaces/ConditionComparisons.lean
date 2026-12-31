/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ConditionComparisons.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopologyUnique
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Conditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FinitenessConditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SchematicLocusRelative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedAbsolute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiLocallyQuasiSeparated

/-!
# Comparisons between the conditions on an algebraic space

The conditions are the `(α)` to `(ι)` of [Stacks, Tag 03JX].

## Main results

* `AlgebraicGeometry.Space.isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme`: `(ι) ⇒ (η)`
* `AlgebraicGeometry.Space.isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated`:
  `(η) ⇒ (ζ)`
* `AlgebraicGeometry.Space.hasFiniteChartFibersAtEveryPoint_of_hasFiniteChartAndRelationFibers`:
  `(γ) ⇒ (α)`
* `AlgebraicGeometry.Space.isAbsolutelyZariskiLocallyQuasiSeparated_of_isZariskiCover`: `(ζ)` is
  Zariski local
* `AlgebraicGeometry.Space.exists_affine_etale_chart_of_point`: every point of an algebraic space
  lies in the image of an étale chart by an affine scheme

## References

* [Stacks Project, Tag 03DY](https://stacks.math.columbia.edu/tag/03DY)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 03KE](https://stacks.math.columbia.edu/tag/03KE)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u u₁ u₂ u₃

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### Quasi-separated and Zariski locally quasi-separated spaces -/


/-- A quasi-separated algebraic space is Zariski locally quasi-separated: `(η) ⇒ (ζ)` in
[Stacks, Tag 03JX]. -/
@[stacks 03JX "(eta) implies (zeta)", stacks 03DY "part (2): Zariski locally quasi-separated"]
theorem isAbsolutelyZariskiLocallyQuasiSeparated_of_isAbsolutelyQuasiSeparated
    (hX : IsAlgebraicSpace B S hS X) (h : IsAbsolutelyQuasiSeparated B S hS X) :
    IsAbsolutelyZariskiLocallyQuasiSeparated B S hS X := by
  have halg : IsAlgebraicSpace B (⊤_ Scheme.{u}) B.contains_terminal (viewOverIntegers B S hS X) :=
    isAlgebraicSpace_relocalize B ⟨S, hS⟩ ⟨⊤_ Scheme.{u}, B.contains_terminal⟩
      ⟨terminal.from S⟩ X hX
  exact ⟨PUnit.{u + 1}, fun _ ↦ ⊤, isZariskiCover_top halg, fun _ ↦
    isQuasiSeparatedOver_of_iso B (⊤_ Scheme.{u}) B.contains_terminal
      (asIso (Subfunctor.ι (⊤ : Subfunctor (viewOverIntegers B S hS X)))).symm h⟩

/-- Let `P` be a property of morphisms of schemes that respects isomorphisms and holds for
identities. An isomorphism of presheaves on the site has `P` after every representable base change.
-/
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
      rw [MorphismProperty.inverseImage_iff, CategoryTheory.Functor.map_id]
      exact hid _⟩
  exact MorphismProperty.presheaf_of_isIso _ f

/-- A presheaf represented by a quasi-separated scheme is a quasi-separated algebraic space:
`(ι) ⇒ (η)` in [Stacks, Tag 03JX]. -/
@[stacks 03JX "(iota) implies (eta)"]
theorem isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme
    (h : IsQuasiSeparatedScheme B S hS X) : IsAbsolutelyQuasiSeparated B S hS X := by
  obtain ⟨U, hU, ⟨hrep⟩⟩ := h
  let e : yoneda.obj U ≅ X := Functor.representableByEquiv hrep
  have hX : IsAlgebraicSpace B S hS X :=
    (isAlgebraicSpace_yoneda B S hS U).of_iso e
  refine isQuasiSeparated_of_etaleAtlas_quasiCompact_projection B S hS X hX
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

/-! ### Finite fibres of charts -/

/-- If every étale chart `U` of `X` by an affine scheme and `U ×_X U` have finite fibres over the
points of `X`, then every such chart has finite fibres: `(γ) ⇒ (α)` in [Stacks, Tag 03JX]. -/
@[stacks 03JX "(gamma) implies (alpha)"]
theorem hasFiniteChartFibersAtEveryPoint_of_hasFiniteChartAndRelationFibers
    (h : HasFiniteChartAndRelationFibersAtEveryPoint B S hS X) :
    HasFiniteChartFibersAtEveryPoint B S hS X :=
  fun x U hU φ hφ ↦ (h x U hU φ hφ).1

/-- Every point of a presheaf represented by a scheme `U` lies in the image of an affine scheme
étale over `U`. -/
theorem exists_isAffine_etaleChart_pointsMap_eq (U : BigFppfOver B S hS)
    (u : points B S hS (yoneda.obj U)) :
    ∃ (V : BigFppfOver B S hS) (j : V ⟶ U) (v : points B S hS (yoneda.obj V)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
      (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (yoneda.map j) ∧
      pointsMap B S hS (yoneda.obj V) (yoneda.map j) v = u := by
  obtain ⟨W, hW, hmem, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (Set.mem_univ (pointsToScheme B S hS U u))
  obtain ⟨V, j, hj, hrange, hV⟩ := BigFppfOver.exists_affineOpen_restrict B S hS U ⟨W, hW⟩
  obtain ⟨v, hv⟩ := exists_pointsMap_yonedaMap_eq_of_mem_range B S hS j u (by rwa [hrange])
  exact ⟨V, j, v, hV, (AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
    @AlgebraicGeometry.Etale.{u} j).2 inferInstance, hv⟩

/-- Every point of an algebraic space over `S` lies in the image of an étale chart by an affine
scheme. -/
theorem exists_affine_etale_chart_of_point (hX : IsAlgebraicSpace B S hS X)
    (x : points B S hS X) :
    ∃ (V : BigFppfOver B S hS) (ψ : yoneda.obj V ⟶ X) (y : points B S hS (yoneda.obj V)),
      IsAffine ((BigFppfOver.toScheme B S hS).obj V) ∧
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS))) ψ ∧
      pointsMap B S hS (yoneda.obj V) ψ y = x := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hX.exists_atlas
  obtain ⟨q, hq⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS X hX U a).mp haSurj x
  obtain ⟨V, j, y, hV, hj, hy⟩ := exists_isAffine_etaleChart_pointsMap_eq B S hS U q
  refine ⟨V, yoneda.map j ≫ a, y, hV, etale_comp_of_scheme B S hS j a
    ((AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS
      @AlgebraicGeometry.Etale.{u} j).1 hj)
    haEtale, ?_⟩
  rw [pointsMap_comp_apply, hy, hq]

/-! ### Zariski locality -/

section Relocalize

variable {C : Type u₁} [Category.{u} C]

/-- If a family of morphisms `F_i ⟶ G` of presheaves on `C / V` is jointly locally surjective, then
so is its image under the extension to `C / W` along `f : V ⟶ W`. -/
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
  obtain ⟨i, y, hy⟩ := (Presheaf.imageSieve_sigmaDesc_apply_iff (C := Over V) (F := F) (G := G) α
    p.val.2 _).mp hg
  refine (Presheaf.imageSieve_sigmaDesc_apply_iff (C := Over W)
      (F := fun i ↦ (OverShriek.relocalizePresheafFunctor f).obj (F i))
      (G := (OverShriek.relocalizePresheafFunctor f).obj G)
      (fun i ↦ (OverShriek.relocalizePresheafFunctor f).map (α i))
      (show ((OverShriek.relocalizePresheafFunctor f).obj G).obj (Opposite.op A) from p)
      _).mpr ⟨i, ⟨⟨g ≫ p.val.1, y⟩, ?_⟩, ?_⟩
  · change (g ≫ p.val.1) ≫ f = g ≫ A.hom
    rw [Category.assoc, p.property]
  · exact Subtype.ext (congrArg (Sigma.mk (g ≫ p.val.1)) hy)

end Relocalize

/-- The extension of presheaves from the big fppf site of `S` to the big fppf site of the terminal
scheme. -/
private noncomputable abbrev toIntegers :
    ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⥤
    ((BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal)ᵒᵖ ⥤ Type u) :=
  OverShriek.relocalizePresheafFunctor (⟨terminal.from S⟩ : B.obj hS ⟶ B.obj B.contains_terminal)

private theorem isAbsolutelyZariskiLocallyQuasiSeparated_of_isZariskiCover_aux {B : BigFppfSite}
    {S : Scheme} (hS : B.Contains S) {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {I : Type u}
    {Xᵢ : I → Subfunctor X} {K : I → Type u}
    {U : (i : I) → K i → Subfunctor (viewOverIntegers B S hS (Xᵢ i).toFunctor)}
    (hU : ∀ (i : I), IsZariskiCover B (⊤_ Scheme) (BigFppfSite.contains_terminal B) (K i) (U i))
    (ι₀ : (i : I) → viewOverIntegers B S hS (Xᵢ i).toFunctor ⟶ viewOverIntegers B S hS X)
    [hfsurj : Presheaf.IsLocallySurjective
      (BigFppfOver.topology B (⊤_ Scheme) (BigFppfSite.contains_terminal B)) (Sigma.desc ι₀)] :
    let a := fun p : Σ i, K i ↦ (U p.1 p.2).ι ≫ ι₀ p.1
    Presheaf.IsLocallySurjective
      (BigFppfOver.topology B (⊤_ Scheme) (BigFppfSite.contains_terminal B))
      (Sigma.desc fun (i : (i : I) × K i) ↦
        ((fun (p : (i : I) × K i) ↦ Subfunctor.range (a p)) i).ι) := by
  intro a
  classical
  have hstep := Presheaf.isLocallySurjective_sigmaDesc_comp
    (BigFppfOver.topology B (⊤_ Scheme.{u}) B.contains_terminal) ι₀
    (fun i j ↦ (U i j).ι) hfsurj fun i ↦ (hU i).2
  constructor
  intro A x
  refine (BigFppfOver.topology B (⊤_ Scheme.{u}) B.contains_terminal).superset_covering ?_
    (hstep.imageSieve_mem x)
  intro T t ht
  obtain ⟨p, y, hy⟩ := (Presheaf.imageSieve_sigmaDesc_apply_iff a x t).mp ht
  exact (Presheaf.imageSieve_sigmaDesc_apply_iff (fun p ↦ (Subfunctor.range (a p)).ι) x t).mpr
    ⟨p, (Subfunctor.toRange (a p)).app _ y, hy⟩

/-- An algebraic space that is covered by Zariski locally quasi-separated open subspaces is Zariski
locally quasi-separated: the case `(ζ)` of [Stacks, Tag 03KE]. -/
@[stacks 03KE "the case (zeta)"]
theorem isAbsolutelyZariskiLocallyQuasiSeparated_of_isZariskiCover
    (I : Type u) (Xᵢ : I → Subfunctor X) (hcover : IsZariskiCover B S hS I Xᵢ)
    (hζ : ∀ i : I, IsAbsolutelyZariskiLocallyQuasiSeparated B S hS (Xᵢ i).toFunctor) :
    IsAbsolutelyZariskiLocallyQuasiSeparated B S hS X := by
  classical
  choose K U hU hq using hζ
  let ι₀ : ∀ i, viewOverIntegers B S hS (Xᵢ i).toFunctor ⟶
      viewOverIntegers B S hS X := fun i ↦ (toIntegers B S hS).map (Xᵢ i).ι
  have hιOpen : ∀ i, IsOpenImmersion B (⊤_ Scheme.{u}) B.contains_terminal (ι₀ i) := fun i ↦
    OverShriek.presheaf_map_relocalize _ (fun _ hk ↦ hk) (hcover.1 i).2
  have hfsurj : Presheaf.IsLocallySurjective
    (BigFppfOver.topology B (⊤_ Scheme.{u}) B.contains_terminal)
      (Sigma.desc ι₀) :=
    relocalize_sigmaDesc_isLocallySurjective B.topology _ _ hcover.2
  set a := fun p : Σ i, K i ↦ (U p.1 p.2).ι ≫ ι₀ p.1 with ha
  have haOpen : ∀ p, IsOpenImmersion B (⊤_ Scheme.{u}) B.contains_terminal (a p) := fun p ↦
    isOpenImmersion_comp B _ B.contains_terminal _ _ ((hU p.1).1 p.2).2 (hιOpen p.1)
  have hamono : ∀ p, Mono (a p) := fun p ↦
    mono_of_isOpenImmersion B (⊤_ Scheme.{u}) B.contains_terminal _ (haOpen p)
  refine ⟨Σ i, K i, fun p ↦ Subfunctor.range (a p), ⟨fun p ↦ ?_, ?_⟩, fun p ↦ ?_⟩
  · exact isOpenSubspace_range_of_open B (⊤_ Scheme.{u}) B.contains_terminal (a p)
      ((hU p.1).1 p.2).1 (haOpen p)
  · exact isAbsolutelyZariskiLocallyQuasiSeparated_of_isZariskiCover_aux hS hU ι₀
  · exact isQuasiSeparatedOver_of_iso B (⊤_ Scheme.{u}) B.contains_terminal
      (asIso (Subfunctor.toRange (a p))) (hq p.1 p.2)

end AlgebraicGeometry.Space

end
