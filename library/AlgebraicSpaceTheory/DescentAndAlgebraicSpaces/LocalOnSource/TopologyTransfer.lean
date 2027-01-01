/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/LocalOnSource/TopologyTransfer.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.SchemeCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartRespectsIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringComposition
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings

/-!
# Properties of morphisms of algebraic spaces that are local on the source

Let `P` be a property of morphisms of schemes that is étale local on the source and target, and let
`τ` be a topology on the algebraic spaces over `S` whose covering families compose and are stable
under base change. If `P` is local on the source for the counterpart of `τ` on schemes, then the
property of morphisms of algebraic spaces that `P` defines is local on the source for `τ` ([Stacks,
Tag 06ER]).

## Main definitions

* `AlgebraicGeometry.Space.Topology.HasCoveringStability`: the `τ`-covering families compose and
  are stable under base change.

## Main results

* `AlgebraicGeometry.Space.isFpqcCovering_of_isPullback`: the base change of an fpqc covering
  family is an fpqc covering family.
* `AlgebraicGeometry.Space.Topology.hasCoveringStability_fpqc`,
  `AlgebraicGeometry.Space.Topology.hasCoveringStability_fppf`,
  `AlgebraicGeometry.Space.Topology.hasCoveringStability_smooth`,
  `AlgebraicGeometry.Space.Topology.hasCoveringStability_etale`: these topologies have this
  stability.
* `AlgebraicGeometry.Space.Topology.isLocalAtSource_of_schemes`: the statement above.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry (yonedaSpace)

universe u v

namespace AlgebraicGeometry.Space

section

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An étale covering family of algebraic spaces over `S` is a covering family for each of the fpqc,
fppf, syntomic, smooth and étale topologies ([Stacks, Tag 03YH]). -/
theorem Topology.isCovering_of_isEtaleCovering (τ : Topology) {I : Type v}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (X : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (f : ∀ i, X i ⟶ F) (hf : IsEtaleCovering B S hS X f) :
    τ.IsCovering B S hS X f := by
  refine ⟨hf.target_isAlgebraicSpace, hf.source_isAlgebraicSpace, ?_⟩
  cases τ with
  | fpqc => exact isFpqcCovering_of_isEtaleCovering B S hS X f hf
  | fppf => exact isFppfCovering_of_isEtaleCovering B S hS hf
  | syntomic => exact isSyntomicCovering_of_isEtaleCovering B S hS hf
  | smooth => exact isSmoothCovering_of_isEtaleCovering B S hS hf
  | etale => exact hf

end

/-- The `τ`-covering families of algebraic spaces over `S` compose and are stable under base
change. -/
structure Topology.HasCoveringStability (τ : Topology)
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) : Prop where
  /-- A `τ`-covering family composed with a `τ`-covering of each of its members by one algebraic
  space is a `τ`-covering family. -/
  comp {I : Type v} {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {Xi Xij : I → (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : ∀ i, Xi i ⟶ X) (g : ∀ i, Xij i ⟶ Xi i) (hf : τ.IsCovering B S hS Xi f)
    (hg : ∀ i, τ.IsCovering B S hS (fun _ : PUnit.{v + 1} ↦ Xij i) (fun _ ↦ g i)) :
    τ.IsCovering B S hS (fun p : Σ _ : I, PUnit.{v + 1} ↦ Xij p.1)
      (fun p ↦ g p.1 ≫ f p.1)
  /-- The base change of a `τ`-covering family along a morphism `g` into its target is a
  `τ`-covering family of the source of `g`. -/
  of_isPullback {I : Type v} {X X' : AlgebraicSpaces B S hS} {Xi A : I → AlgebraicSpaces B S hS}
    {f : ∀ i, Xi i ⟶ X} {g : X' ⟶ X} {p : ∀ i, A i ⟶ X'} {q : ∀ i, A i ⟶ Xi i}
    (h : ∀ i, IsPullback (p i) (q i) g (f i))
    (hf : τ.IsCovering B S hS (fun i ↦ (Xi i).obj) (fun i ↦ (f i).hom)) :
    τ.IsCovering B S hS (fun i ↦ (A i).obj) (fun i ↦ (p i).hom)

section

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {B S hS} in
/-- The base change of a family of morphisms that is jointly surjective on points is so, too. -/
private theorem iUnion_range_pointsMap_of_isPullback {I : Type v} {X X' : AlgebraicSpaces B S hS}
    {Xi A : I → AlgebraicSpaces B S hS} {f : ∀ i, Xi i ⟶ X} {g : X' ⟶ X} {p : ∀ i, A i ⟶ X'}
    {q : ∀ i, A i ⟶ Xi i} (h : ∀ i, IsPullback (p i) (q i) g (f i))
    (hf : ⋃ i, Set.range (pointsMap B S hS (Xi i).obj (f i).hom) = Set.univ) :
    ⋃ i, Set.range (pointsMap B S hS (A i).obj (p i).hom) = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  obtain ⟨i, z, hz⟩ := Set.mem_iUnion.1 (hf.ge (Set.mem_univ (pointsMap B S hS X'.obj g.hom x)))
  obtain ⟨w, hw, -⟩ := exists_point_of_isPullback B S hS (h i) x z hz.symm
  exact Set.mem_iUnion.2 ⟨i, w, hw⟩

variable {B S hS} in
/-- The base change of an fpqc covering family of algebraic spaces over `S` is an fpqc covering
family. -/
theorem isFpqcCovering_of_isPullback {I : Type v} {X X' : AlgebraicSpaces B S hS}
    {Xi A : I → AlgebraicSpaces B S hS} {f : ∀ i, Xi i ⟶ X} {g : X' ⟶ X} {p : ∀ i, A i ⟶ X'}
    {q : ∀ i, A i ⟶ Xi i} (h : ∀ i, IsPullback (p i) (q i) g (f i))
    (hf : IsFpqcCovering B S hS fun i ↦ (f i).hom) : IsFpqcCovering B S hS fun i ↦ (p i).hom := by
  refine ⟨fun i ↦ (isFlat_isStableUnderBaseChange B S hS).of_isPullback (h i).flip (hf.1 i),
    fun T k ↦ ?_⟩
  obtain ⟨U, hfinite, hU, hfactor⟩ := hf.2 T (k ≫ g.hom)
  refine ⟨U, hfinite, hU, fun j ↦ ?_⟩
  obtain ⟨i, a, ha⟩ := hfactor j
  let k' : schemeSpace ((BigAffineFppf.inclusion B S hS).obj (U.X j)) ⟶ X' :=
    ObjectProperty.homMk (yoneda.map ((BigAffineFppf.inclusion B S hS).map (U.f j)) ≫ k)
  have hk : k' ≫ g = (ObjectProperty.homMk a : schemeSpace _ ⟶ Xi i) ≫ f i :=
    ObjectProperty.hom_ext _ ((Category.assoc _ _ _).trans ha.symm)
  exact ⟨i, ((h i).lift k' _ hk).hom, congrArg (·.hom) ((h i).lift_fst k' _ hk)⟩

/-- The fpqc covering families of algebraic spaces over `S` compose and are stable under base change
(see [Stacks, Tag 03MR]). -/
theorem Topology.hasCoveringStability_fpqc :
    Topology.HasCoveringStability.{u, v} .fpqc B S hS where
  comp {_ _ _ Xij} f g hf hg :=
    ⟨hf.1, fun p ↦ (hg p.1).2.1 ⟨⟩, isFpqcCovering_comp B S hS (J := fun _ ↦ PUnit.{v + 1})
      (Xij := fun p ↦ Xij p.1) hf.1 hf.2.1 (fun i _ ↦ (hg i).2.1 ⟨⟩) f (fun i _ ↦ g i) hf.2.2
        fun i ↦ (hg i).2.2⟩
  of_isPullback {_ _ X' _ A} _ _ _ _ h hf :=
    ⟨X'.property, fun i ↦ (A i).property, isFpqcCovering_of_isPullback h hf.2.2⟩

/-- The fppf covering families of algebraic spaces over `S` compose and are stable under base change
([Stacks, Tag 03Y9]). -/
theorem Topology.hasCoveringStability_fppf :
    Topology.HasCoveringStability.{u, v} .fppf B S hS where
  comp {I _ Xi Xij} f g hf hg :=
    ⟨hf.1, fun p ↦ (hg p.1).2.1 ⟨⟩, isFppfCovering_comp B S hS I (fun _ ↦ PUnit.{v + 1}) Xi
      (fun i _ ↦ Xij i) f (fun i _ ↦ g i) hf.2.2 fun i ↦ (hg i).2.2⟩
  of_isPullback {_ _ X' _ A} _ _ _ _ h hf :=
    ⟨X'.property, fun i ↦ (A i).property, X'.property, fun i ↦ (A i).property,
      fun i ↦ (isFlat_isStableUnderBaseChange B S hS).of_isPullback (h i).flip (hf.2.2.flat i),
      fun i ↦ (isLocallyOfFinitePresentation_isStableUnderBaseChange B S hS).of_isPullback
        (h i).flip (hf.2.2.locallyOfFinitePresentation i),
      iUnion_range_pointsMap_of_isPullback h hf.2.2.jointly_surjective⟩

/-- The smooth covering families of algebraic spaces over `S` compose and are stable under base
change ([Stacks, Tag 041D]). -/
theorem Topology.hasCoveringStability_smooth :
    Topology.HasCoveringStability.{u, v} .smooth B S hS where
  comp f g hf hg := by
    have hU (p : Σ _, PUnit.{v + 1}) := (hg p.1).2.1 ⟨⟩
    refine ⟨hf.1, hU, hf.1, hU, fun p ↦ isSmooth_comp B S hS (hU p) (hf.2.1 p.1) hf.1 _ _
      ((hg p.1).2.2.smooth ⟨⟩) (hf.2.2.smooth p.1), Set.eq_univ_of_forall fun x ↦ ?_⟩
    obtain ⟨i, y, hy⟩ := Set.mem_iUnion.1 (hf.2.2.jointly_surjective.ge (Set.mem_univ x))
    obtain ⟨_, z, hz⟩ := Set.mem_iUnion.1 ((hg i).2.2.jointly_surjective.ge (Set.mem_univ y))
    exact Set.mem_iUnion.2 ⟨⟨i, ⟨⟩⟩, z,
      (congrFun (pointsMap_comp B S hS _ _ _) z).trans ((congrArg _ hz).trans hy)⟩
  of_isPullback {_ _ X' _ A} _ _ _ _ h hf :=
    ⟨X'.property, fun i ↦ (A i).property, X'.property, fun i ↦ (A i).property,
      fun i ↦ (isSmooth_isStableUnderBaseChange B S hS).of_isPullback (h i).flip (hf.2.2.smooth i),
      iUnion_range_pointsMap_of_isPullback h hf.2.2.jointly_surjective⟩

/-- The étale covering families of algebraic spaces over `S` compose and are stable under base
change ([Stacks, Tag 041F]). -/
theorem Topology.hasCoveringStability_etale :
    Topology.HasCoveringStability.{u, v} .etale B S hS where
  comp {_ _ Xi Xij} f g hf hg :=
    ⟨hf.1, fun p ↦ (hg p.1).2.1 ⟨⟩, isEtaleCovering_comp B S hS (fun _ ↦ PUnit.{v + 1}) Xi f
      (fun i _ ↦ Xij i) (fun i _ ↦ g i) hf.2.2 fun i ↦ (hg i).2.2⟩
  of_isPullback {_ _ X' _ A} _ _ _ _ h hf :=
    ⟨X'.property, fun i ↦ (A i).property, X'.property, fun i ↦ (A i).property,
      fun i ↦ isEtale_of_isPullback B S hS _ _ _ _ (h i).flip (hf.2.2.etale i),
      iUnion_range_pointsMap_of_isPullback h hf.2.2.jointly_surjective⟩

/-- A `τ`-covering family composed with a surjective étale atlas of each of its members is a
`τ`-covering family. -/
theorem Topology.isCovering_etaleAtlases_comp (τ : Topology)
    (hτ : Topology.HasCoveringStability.{u, v} τ B S hS) {I : Type v}
    (Z : I → AlgebraicSpaces B S hS) (V : AlgebraicSpaces B S hS) (g : ∀ i, Z i ⟶ V)
    (hbase : τ.IsCovering B S hS (fun i ↦ (Z i).obj) (fun i ↦ (g i).hom))
    (U : I → BigFppfOver B S hS) (a : ∀ i, yoneda.obj (U i) ⟶ (Z i).obj)
    (hsurj : ∀ i, (MorphismProperty.inverseImage
      (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (a i))
    (hetale : ∀ i, (MorphismProperty.inverseImage
      (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf (a i)) :
    τ.IsCovering B S hS (fun p : Σ _ : I, PUnit.{v + 1} ↦ yoneda.obj (U p.1))
      (fun p ↦ a p.1 ≫ (g p.1).hom) :=
  hτ.comp (fun i ↦ (g i).hom) a hbase fun i ↦
    Topology.isCovering_of_isEtaleCovering B S hS τ _ _
      (isEtaleCovering_atlas B S hS (hbase.2.1 i) (hsurj i) (hetale i))

/-- The base change of a `τ`-covering family `{Zᵢ ⟶ X}` along a morphism `U ⟶ X` from an object of
the site is a `τ`-covering family of `U`. -/
theorem Topology.isCovering_baseChange_of_chart (τ : Topology)
    (hτ : Topology.HasCoveringStability.{u, v} τ B S hS) {I : Type v}
    {X : AlgebraicSpaces B S hS} (Zi : I → AlgebraicSpaces B S hS) (gi : ∀ i, Zi i ⟶ X)
    (hcover : τ.IsCovering B S hS (fun i ↦ (Zi i).obj) (fun i ↦ (gi i).hom))
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X.obj) :
    ∃ (Ai : I → AlgebraicSpaces B S hS)
      (qi : ∀ i, Ai i ⟶ AlgebraicGeometry.yonedaSpace B S hS U) (projZ : ∀ i, Ai i ⟶ Zi i),
        τ.IsCovering B S hS (fun i ↦ (Ai i).obj) (fun i ↦ (qi i).hom) ∧
        ∀ i, IsPullback (qi i) (projZ i)
          (ObjectProperty.homMk a : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X) (gi i) := by
  let au : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X := ObjectProperty.homMk a
  exact ⟨fun i ↦ AlgebraicSpaces.fiberProduct B S hS au (gi i),
    fun i ↦ ObjectProperty.homMk (Limits.pullback.fst au.hom (gi i).hom),
    fun i ↦ ObjectProperty.homMk (Limits.pullback.snd au.hom (gi i).hom),
    hτ.of_isPullback (fun i ↦ AlgebraicSpaces.isPullback_fiberProduct B S hS au (gi i)) hcover,
    fun i ↦ AlgebraicSpaces.isPullback_fiberProduct B S hS au (gi i)⟩

/-- Let `{Zᵢ ⟶ X}` be a `τ`-covering family and `a : U ⟶ X` an étale chart. There are étale charts
`Wᵢ ⟶ Zᵢ` and morphisms `Wᵢ ⟶ U` over `X` that form a covering family of schemes for the
counterpart of `τ`. If `a` is surjective, then so is each `Wᵢ ⟶ Zᵢ`. -/
theorem Topology.exists_isCovering_yoneda_of_chart (τ : Topology)
    (hτ : Topology.HasCoveringStability.{u, v} τ B S hS) {I : Type v}
    {X : AlgebraicSpaces B S hS} (Zi : I → AlgebraicSpaces B S hS) (gi : ∀ i, Zi i ⟶ X)
    (hcover : τ.IsCovering B S hS (fun i ↦ (Zi i).obj) (fun i ↦ (gi i).hom))
    (U : BigFppfOver B S hS) (a : yoneda.obj U ⟶ X.obj)
    (ha : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    ∃ (W : I → BigFppfOver B S hS) (d : ∀ p : Σ _ : I, PUnit.{v + 1}, W p.1 ⟶ U)
      (c : ∀ i, yoneda.obj (W i) ⟶ (Zi i).obj),
      Presieve.ofArrows (fun p ↦ (BigFppfOver.toScheme B S hS).obj (W p.1))
        (fun p ↦ (BigFppfOver.toScheme B S hS).map (d p)) ∈
        τ.schemePrecoverage ((BigFppfOver.toScheme B S hS).obj U) ∧
      (∀ i, yoneda.map (d ⟨i, PUnit.unit⟩) ≫ a = c i ≫ (gi i).hom) ∧
      (∀ i, (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf (c i)) ∧
      ((MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf a →
        ∀ i, (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf (c i)) := by
  obtain ⟨Ai, qi, projZ, hAi, hpb⟩ :=
    Topology.isCovering_baseChange_of_chart B S hS τ hτ Zi gi hcover U a
  choose W w hsurjW hetaleW using fun i ↦ (Ai i).property.exists_atlas
  let d : ∀ p : Σ _ : I, PUnit.{v + 1}, W p.1 ⟶ U :=
    fun p ↦ yoneda.preimage (w p.1 ≫ (qi p.1).hom)
  have hd (p : Σ _ : I, PUnit.{v + 1}) : yoneda.map (d p) = w p.1 ≫ (qi p.1).hom := by
    simp [d]
  have hcov : τ.IsCovering B S hS (fun p : Σ _ : I, PUnit.{v + 1} ↦ yoneda.obj (W p.1))
      (fun p ↦ yoneda.map (d p)) := by
    simpa only [hd] using
      Topology.isCovering_etaleAtlases_comp B S hS τ hτ Ai _ qi hAi W w hsurjW hetaleW
  have hproj (i : I) : IsEtale B S hS (projZ i).hom :=
    isEtale_of_isPullback B S hS (qi i) (projZ i) _ (gi i) (hpb i)
      ((isEtale_iff_presheaf_of_yoneda B S hS a).2 ha)
  refine ⟨W, d, fun i ↦ w i ≫ (projZ i).hom,
    Topology.isCovering_yoneda B S hS τ (fun p : Σ _ : I, PUnit.{v + 1} ↦ W p.1) U d hcov,
    fun i ↦ ?_, fun i ↦ (isEtale_iff_presheaf_of_yoneda B S hS _).1
      (isEtale_comp B S hS ((isEtale_iff_presheaf_of_yoneda B S hS (w i)).2 (hetaleW i)) (hproj i)),
    fun haSurj i ↦ (presheafSurjective_iff_isSurjective_yoneda B S hS _ (Zi i).property _ _).mpr
      (isSurjective_comp B S hS
        ((presheafSurjective_iff_isSurjective_yoneda B S hS _ (Ai i).property _ _).mp (hsurjW i))
        (isSurjective_of_isPullback B S hS (hpb i)
          ((presheafSurjective_iff_isSurjective_yoneda B S hS _ X.property _ _).mp haSurj)))⟩
  have hbase : (qi i).hom ≫ a = (projZ i).hom ≫ (gi i).hom :=
    congrArg (fun k ↦ k.hom) (hpb i).w
  simp only [hd, Category.assoc, hbase]

/-- Let two families of morphisms to `X` generate the same presieve. If the composites of one
family with `f` have a property that respects isomorphisms, then so do those of the other. -/
private theorem comp_of_ofArrows_eq {C : Type*} [Category C] (Q : MorphismProperty C)
    [Q.RespectsIso] {X Y : C} {I J : Type*} {A : I → C} {B : J → C} (a : ∀ i, A i ⟶ X)
    (b : ∀ j, B j ⟶ X) (h : Presieve.ofArrows A a = Presieve.ofArrows B b) (f : X ⟶ Y)
    (hb : ∀ j, Q (b j ≫ f)) (i : I) : Q (a i ≫ f) := by
  obtain ⟨j, _, hij⟩ := Presieve.ofArrows_surj b (a i) (h ▸ Presieve.ofArrows.mk i)
  rw [hij, Category.assoc]
  exact MorphismProperty.RespectsIso.precomp Q _ _ (hb j)

/-- Let `P` be étale local on the source and target, and local on the source for the counterpart of
`τ`. If `f` has `P` on every étale chart, then so do the composites of `f` with the members of a
`τ`-covering family. -/
theorem Topology.holdsOnEveryEtaleChart_comp_of_isCovering (τ : Topology)
    (hτ : Topology.HasCoveringStability.{u, v} τ B S hS) (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P) [P.IsLocalAtSource τ.schemePrecoverage]
    {I : Type v} {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (Zi : I → AlgebraicSpaces B S hS)
    (gi : ∀ i, Zi i ⟶ X)
    (hcover : τ.IsCovering B S hS (fun i ↦ (Zi i).obj) (fun i ↦ (gi i).hom))
    (hf : HoldsOnEveryEtaleChart B S hS P f.hom) (j : I) :
    HoldsOnEveryEtaleChart B S hS P (gi j ≫ f).hom := by
  obtain ⟨V, b, hbSurj, hbEtale⟩ := Y.property.exists_atlas
  obtain ⟨T0, t, alpha, hα, htSurj, htEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS
      X.property Y.property f.hom V b hbSurj hbEtale
  obtain ⟨W, d, c, hcov, hsq, hc, hcSurj⟩ :=
    Topology.exists_isCovering_yoneda_of_chart B S hS τ hτ Zi gi hcover T0 t htEtale
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS P hP (Zi j).property
    Y.property _).2 ⟨W j, V, c j, b, d ⟨j, PUnit.unit⟩ ≫ alpha, hc j, hbEtale,
      hcSurj htSurj j, ?_, ?_⟩
  · change _ = c j ≫ (gi j).hom ≫ f.hom
    rw [Functor.map_comp, Category.assoc, ← hα, reassoc_of% hsq j]
  · rw [Functor.map_comp]
    exact (‹P.IsLocalAtSource τ.schemePrecoverage›).comp hcov
      ((BigFppfOver.toScheme B S hS).map (d ⟨j, PUnit.unit⟩))
      (.mk (⟨j, PUnit.unit⟩ : Σ _ : I, PUnit.{v + 1}))
      (hf T0 V t b alpha htEtale hbEtale hα.symm)

/-- If `P` is local on the source for the counterpart of `τ` and the composites of `f` with the
members of a `τ`-covering family have `P` on every étale chart, then so does `f`. -/
theorem Topology.holdsOnEveryEtaleChart_of_isCovering (τ : Topology)
    (hτ : Topology.HasCoveringStability.{u, v} τ B S hS) (P : MorphismProperty Scheme.{u})
    [P.IsLocalAtSource τ.schemePrecoverage] {I : Type v} {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (Zi : I → AlgebraicSpaces B S hS) (gi : ∀ i, Zi i ⟶ X)
    (hcover : τ.IsCovering B S hS (fun i ↦ (Zi i).obj) (fun i ↦ (gi i).hom))
    (hall : ∀ j, HoldsOnEveryEtaleChart B S hS P (gi j ≫ f).hom) :
    HoldsOnEveryEtaleChart B S hS P f.hom := by
  intro U V a b h ha hb hcomm
  obtain ⟨W, d, c, hcov, hsq, hc, -⟩ :=
    Topology.exists_isCovering_yoneda_of_chart B S hS τ hτ Zi gi hcover U a ha
  refine (‹P.IsLocalAtSource τ.schemePrecoverage›).of_forall_comp hcov fun _ k hk ↦ ?_
  rcases hk with ⟨⟨i, ⟨⟩⟩⟩
  rw [← Functor.map_comp]
  exact hall i (W i) V (c i) b _ (hc i) hb
    (show yoneda.map (d ⟨i, PUnit.unit⟩ ≫ h) ≫ b = c i ≫ (gi i).hom ≫ f.hom by
      rw [Functor.map_comp, Category.assoc, hcomm, reassoc_of% hsq i])

/-- Having `P` on every étale chart respects isomorphisms of algebraic spaces. -/
theorem holdsOnEveryEtaleChart_respectsIso (P : MorphismProperty Scheme.{u}) :
    MorphismProperty.RespectsIso
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦ HoldsOnEveryEtaleChart B S hS P f.hom) :=
  have := holdsOnEveryEtaleChart_respectsIso_presheaf B S hS P
  MorphismProperty.RespectsIso.inverseImage
    (fun ⦃F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u⦄ (f : F ⟶ G) ↦ HoldsOnEveryEtaleChart B S hS P f)
    (ObjectProperty.ι (IsAlgebraicSpace B S hS))

/-- Let `P` be étale local on the source and target, and local on the source for the counterpart of
`τ` on schemes. If the `τ`-covering families compose and are stable under base change, then the
property of having `P` on every étale chart is local on the source for `τ`. This is [Stacks, Tag
06ER] for such a `τ`. -/
@[stacks 06ER "for a topology whose coverings compose and are stable under base change"]
theorem Topology.isLocalAtSource_of_schemes (τ : Topology)
    (hτ : Topology.HasCoveringStability.{u, v} τ B S hS) (P : MorphismProperty Scheme.{u})
    (hP : IsEtaleLocalOnSourceAndTarget P) [P.IsLocalAtSource τ.schemePrecoverage] :
    MorphismProperty.IsLocalAtSource
      (fun ⦃F G : AlgebraicSpaces B S hS⦄ (f : F ⟶ G) ↦
        HoldsOnEveryEtaleChart B S hS P f.hom)
      (Topology.precoverage.{u, v} τ B S hS) := by
  let Q : MorphismProperty (AlgebraicSpaces B S hS) :=
    fun {F G} f ↦ HoldsOnEveryEtaleChart B S hS P f.hom
  have : Q.RespectsIso := holdsOnEveryEtaleChart_respectsIso B S hS P
  refine MorphismProperty.IsLocalAtSource.mk_of_iff_of_zeroHypercover fun f E ↦ ?_
  obtain ⟨I, Zi, gi, hpres, hcover⟩ := E.mem₀
  exact ⟨fun hf ↦ comp_of_ofArrows_eq Q E.f gi hpres f
      (Topology.holdsOnEveryEtaleChart_comp_of_isCovering B S hS τ hτ P hP f Zi gi hcover hf),
    fun hall ↦ Topology.holdsOnEveryEtaleChart_of_isCovering B S hS τ hτ P f Zi gi hcover
      (comp_of_ofArrows_eq Q gi E.f hpres.symm f hall)⟩

end

end AlgebraicGeometry.Space

end
