/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ApproximationSteps.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.SetTheory.Affine
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts

/-!
# Limits of affine objects in the big fppf site

A cofiltered limit of affine objects of the big fppf site of `S` exists in the site if the limit of
the schemes is below the cutoff. It is if the index is small, or if the objects are subobjects of
one object. So the projections from a limit of algebraic spaces with affine transition morphisms
are affine.

## Main definitions

* `AlgebraicGeometry.BigFppfOver.LimitInSite`: the limit of the schemes of a diagram is below the
  cutoff.
* `AlgebraicGeometry.Space.IsSiteSmall`: a system with a small index, or of monomorphisms.
* `AlgebraicGeometry.Space.SiteContainsBaseChangeLimits`: the limits of the affine base changes of
  a system are in the site.

## Main results

* `AlgebraicGeometry.Scheme.size_le_of_isLimit_of_isAffine`: the size of a limit of affine schemes.
* `AlgebraicGeometry.BigFppfOver.hasLimit_of_isAffine_of_limitInSite`: such a diagram of affine
  objects has a limit.
* `AlgebraicGeometry.Space.isLimitPullbackLimitOverPost`: the base change of a limit is the limit
  of the base changes.
* `AlgebraicGeometry.Space.isAffineHom_limitπ_of_siteContainsBaseChangeLimits`: the projections
  from a limit with affine transition morphisms are affine.

## References

* [Stacks Project, Tag 03XP](https://stacks.math.columbia.edu/tag/03XP)
* [Stacks Project, Tag 07SD](https://stacks.math.columbia.edu/tag/07SD)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal

universe u

namespace CategoryTheory

section SliceSize

variable {I : Type u} [Category.{u} I]

/-- There are at most as many objects over `i` as morphisms to `i`. -/
theorem mk_over_le (i : I) : #(Over i) ≤ #(Σ j : I, (j ⟶ i)) :=
  Cardinal.mk_le_of_surjective (f := fun p : Σ j : I, (j ⟶ i) ↦ Over.mk p.2)
    fun X ↦ ⟨⟨X.left, X.hom⟩, rfl⟩

/-- If a category has fewer objects than the cofinality of `κ`, and fewer morphisms between any
two, then there are fewer objects over `i` than this cofinality. -/
theorem mk_over_lt {κ : Cardinal.{u}} (hκ : ℵ₀ < κ.ord.cof)
    (hI : #I < κ.ord.cof) (hhom : ∀ j j' : I, #(j ⟶ j') < κ.ord.cof) (i : I) :
    #(Over i) < κ.ord.cof := by
  refine (mk_over_le i).trans_lt ?_
  rw [Cardinal.mk_sigma]
  refine (Cardinal.sum_le_mk_mul_iSup _).trans_lt ?_
  exact Cardinal.mul_lt_of_lt hκ.le hI
    (Cardinal.iSup_lt_of_lt_cof_ord (by rwa [Ordinal.cof_ord_cof]) fun j ↦ hhom j i)

/-- If a category has fewer than `κ` objects, and at most `ν < κ` morphisms between any two, then
it has fewer than `κ` objects over `i`. -/
theorem mk_over_lt_of_mk_hom_le {κ ν : Cardinal.{u}} (hκ : ℵ₀ < κ) (hI : #I < κ)
    (hν : ν < κ) (hhom : ∀ j j' : I, #(j ⟶ j') ≤ ν) (i : I) : #(Over i) < κ := by
  refine (mk_over_le i).trans_lt ?_
  rw [Cardinal.mk_sigma]
  exact (Cardinal.sum_le_mk_mul_iSup _).trans_lt
    (Cardinal.mul_lt_of_lt hκ.le hI ((ciSup_le' fun j ↦ hhom j i).trans_lt hν))

end SliceSize

/-- If the objects of a cofiltered diagram are compatibly subobjects of `T`, then so is its limit.
-/
theorem Limits.mono_π_app_comp {C : Type*} [Category C] {J : Type*} [Category J] [IsCofiltered J]
    {V : J ⥤ C} {T : C} (ρ : ∀ j, V.obj j ⟶ T)
    (hρ : ∀ {j k : J} (f : j ⟶ k), V.map f ≫ ρ k = ρ j) (hmono : ∀ j, Mono (ρ j))
    {c : Cone V} (hc : IsLimit c) (j₀ : J) : Mono (c.π.app j₀ ≫ ρ j₀) := by
  have key : ∀ j : J, c.π.app j ≫ ρ j = c.π.app j₀ ≫ ρ j₀ := by
    intro j
    obtain ⟨n, u, v, -⟩ := IsCofilteredOrEmpty.cone_objs (C := J) j j₀
    have h₁ : c.π.app n ≫ ρ n = c.π.app j ≫ ρ j := by
      rw [← hρ u, ← Category.assoc, c.w u]
    have h₂ : c.π.app n ≫ ρ n = c.π.app j₀ ≫ ρ j₀ := by
      rw [← hρ v, ← Category.assoc, c.w v]
    rw [← h₁, h₂]
  refine ⟨fun {_} g h hgh ↦ hc.hom_ext fun j ↦ ?_⟩
  have := hmono j
  refine (cancel_mono (ρ j)).1 ?_
  rwa [Category.assoc, Category.assoc, key j]

end CategoryTheory

namespace AlgebraicGeometry

/-! ### The size of a limit of affine schemes -/

section AffineDiagram

variable {J : Type u} [Category.{u} J]

/-- The size of a cofiltered limit of affine schemes of size at most `μ` is at most
`max ℵ₀ (#J * μ)`. -/
theorem Scheme.size_le_of_isLimit_of_isAffine [IsCofiltered J] (V : J ⥤ Scheme.{u})
    (hV : ∀ j, IsAffine (V.obj j)) {μ : Cardinal.{u}} (hsize : ∀ j, (V.obj j).size ≤ μ)
    {c : Cone V} (hc : IsLimit c) :
    c.pt.size ≤ max ℵ₀ (#J * μ) := by
  have hpt : IsAffine c.pt := Scheme.isAffine_of_isLimit c hc
  have hΓ : ∀ j, #Γ(V.obj j, ⊤) ≤ μ := by
    intro j
    have := hV j
    refine le_trans ?_ (hsize j)
    rw [Scheme.size_of_isAffine (V.obj j)]
    exact le_max_right _ _
  have h₁ : #Γ(c.pt, ⊤) ≤ #(Σ j : J, Γ(V.obj j, ⊤)) := by
    refine Cardinal.mk_le_of_surjective (f := fun p : Σ j : J, Γ(V.obj j, ⊤) ↦
      show Γ(c.pt, ⊤) from (c.π.app p.1).appTop p.2) ?_
    intro x
    obtain ⟨j, y, hy⟩ := exists_appTop_π_eq_of_isAffine_of_isLimit V c hc x
    exact ⟨⟨j, y⟩, hy⟩
  have h₂ : #(Σ j : J, Γ(V.obj j, ⊤)) ≤ #J * μ := by
    rw [Cardinal.mk_sigma]
    exact (Cardinal.sum_le_mk_mul_iSup _).trans (mul_le_mul_right (ciSup_le' hΓ) _)
  rw [Scheme.size_of_isAffine c.pt]
  exact max_le_max le_rfl (h₁.trans h₂)

/-- A cofiltered limit of affine schemes has size below `κ` if the index has fewer than `κ` objects
and the sizes of the stages have a bound `μ < κ`. -/
theorem Scheme.size_lt_of_isLimit_of_isAffine_of_le [IsCofiltered J] {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (V : J ⥤ Scheme.{u}) (hV : ∀ j, IsAffine (V.obj j))
    (hJ : #J < κ) {μ : Cardinal.{u}} (hμ : μ < κ) (hsize : ∀ j, (V.obj j).size ≤ μ)
    {c : Cone V} (hc : IsLimit c) :
    c.pt.size < κ :=
  (Scheme.size_le_of_isLimit_of_isAffine V hV hsize hc).trans_lt
    (max_lt hκ (Cardinal.mul_lt_of_lt hκ.le hJ hμ))

/-- A cofiltered limit of affine schemes of size below `κ` has size below `κ` if the index has
fewer objects than the cofinality of `κ`. -/
theorem Scheme.size_lt_of_isLimit_of_isAffine [IsCofiltered J] {κ : Cardinal.{u}}
    (hκ : ℵ₀ < κ) (V : J ⥤ Scheme.{u}) (hV : ∀ j, IsAffine (V.obj j))
    (hJ : #J < κ.ord.cof) (hsize : ∀ j, (V.obj j).size < κ) {c : Cone V} (hc : IsLimit c) :
    c.pt.size < κ :=
  Scheme.size_lt_of_isLimit_of_isAffine_of_le hκ V hV (hJ.trans_le (Ordinal.cof_ord_le κ))
    (Cardinal.iSup_lt_of_lt_cof_ord hJ hsize)
    (fun j ↦ le_ciSup Cardinal.bddAbove_of_small j) hc

end AffineDiagram

/-! ### Limits of affine objects of the site -/

section SiteDiagram

variable {J : Type u} [Category.{u} J] {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The diagram of schemes of a diagram in the big fppf site of `S`. -/
abbrev underlyingDiagram (V : J ⥤ BigFppfOver B S hS) : J ⥤ Scheme.{u} :=
  (V ⋙ BigFppfOver.forget B S hS) ⋙ B.inclusion

/-- The limit of the schemes of a diagram in the big fppf site of `S` is below the cutoff. -/
def BigFppfOver.LimitInSite (V : J ⥤ BigFppfOver B S hS) : Prop :=
  ∀ c : Cone (underlyingDiagram V), IsLimit c → schemeSizeBelow B.cutoff c.pt

/-- A diagram in the big fppf site of `S` is small if its index has fewer objects than the
cofinality of the cutoff, or if its objects are compatibly subobjects of one object. -/
def BigFppfOver.IsSiteSmallDiagram (V : J ⥤ BigFppfOver B S hS) : Prop :=
  #J < B.cutoff.ord.cof ∨
    ∃ (T : BigFppfOver B S hS) (ρ : ∀ j, V.obj j ⟶ T),
      (∀ {j k : J} (f : j ⟶ k), V.map f ≫ ρ k = ρ j) ∧
        ∀ j, Mono ((BigFppfOver.toScheme B S hS).map (ρ j))

/-- A diagram is small if its index has fewer objects than the cofinality of the cutoff. -/
theorem BigFppfOver.IsSiteSmallDiagram.of_lt_cof {V : J ⥤ BigFppfOver B S hS}
    (hJ : #J < B.cutoff.ord.cof) : BigFppfOver.IsSiteSmallDiagram V :=
  Or.inl hJ

/-- A diagram is small if its schemes are compatibly subobjects of the scheme of one object. -/
theorem BigFppfOver.IsSiteSmallDiagram.of_mono {V : J ⥤ BigFppfOver B S hS}
    (T : BigFppfOver B S hS) (ρ : ∀ j, V.obj j ⟶ T)
    (hρ : ∀ {j k : J} (f : j ⟶ k), V.map f ≫ ρ k = ρ j)
    (hmono : ∀ j, Mono ((BigFppfOver.toScheme B S hS).map (ρ j))) :
    BigFppfOver.IsSiteSmallDiagram V :=
  Or.inr ⟨T, ρ, hρ, hmono⟩

/-- A diagram is small if its presheaves are compatibly subobjects of a representable one. -/
theorem BigFppfOver.IsSiteSmallDiagram.of_mono_yoneda {V : J ⥤ BigFppfOver B S hS}
    {E : J ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (iso : V ⋙ yoneda ≅ E)
    (T : BigFppfOver B S hS) (ρ : ∀ j, E.obj j ⟶ yoneda.obj T)
    (hρ : ∀ {j k : J} (f : j ⟶ k), E.map f ≫ ρ k = ρ j)
    (hmono : ∀ j, Mono (ρ j)) : BigFppfOver.IsSiteSmallDiagram V := by
  refine .of_mono T (fun j ↦ yoneda.preimage (iso.hom.app j ≫ ρ j))
    (fun f ↦ yoneda.map_injective ?_) fun j ↦ ?_
  · rw [Functor.map_comp, Functor.map_preimage, Functor.map_preimage, ← hρ f]
    exact iso.hom.naturality_assoc f _
  · have := hmono j
    have : Mono (yoneda.preimage (iso.hom.app j ≫ ρ j)) := yoneda.mono_of_mono_map (by
      rw [Functor.map_preimage]
      infer_instance)
    infer_instance

/-- An endofunctor that preserves monomorphisms preserves small diagrams. -/
theorem BigFppfOver.IsSiteSmallDiagram.comp {V : J ⥤ BigFppfOver B S hS}
    (Φ : BigFppfOver B S hS ⥤ BigFppfOver B S hS) [Φ.PreservesMonomorphisms]
    (hV : BigFppfOver.IsSiteSmallDiagram V) :
    BigFppfOver.IsSiteSmallDiagram (V ⋙ Φ) := by
  rcases hV with h | ⟨T, ρ, hρ, hmono⟩
  · exact Or.inl h
  refine .of_mono (Φ.obj T) (fun j ↦ Φ.map (ρ j))
    (fun f ↦ by rw [← hρ f]; exact (Φ.map_comp _ _).symm) fun j ↦ ?_
  have : Mono (ρ j) := (BigFppfOver.toScheme B S hS).mono_of_mono_map (hmono j)
  infer_instance

/-- The schemes of a diagram of affine objects have a limit. -/
private theorem hasLimit_underlyingDiagram (V : J ⥤ BigFppfOver B S hS)
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j))) :
    HasLimit (underlyingDiagram V) :=
  have : ∀ j, IsAffine ((underlyingDiagram V).obj j) := hV
  CofilteredLimit.hasLimit_of_isAffine (underlyingDiagram V)

/-- The inclusion of the schemes below the cutoff creates a limit that is below the cutoff. -/
@[instance_reducible]
private noncomputable def createsLimitInclusion (V : J ⥤ BigFppfOver B S hS)
    [HasLimit (underlyingDiagram V)] (hL : BigFppfOver.LimitInSite V) :
    CreatesLimit (V ⋙ BigFppfOver.forget B S hS) B.inclusion :=
  Limits.createsLimitFullSubcategoryInclusion _ (hL _ (limit.isLimit (underlyingDiagram V)))

end SiteDiagram

section CofilteredSiteDiagram

variable {J : Type u} [Category.{u} J] [IsCofiltered J] {B : BigFppfSite.{u}} {S : Scheme.{u}}
  {hS : B.Contains S}

/-- The limit of a cofiltered diagram of subobjects of one object is in the site. -/
theorem BigFppfOver.limitInSite_of_mono {V : J ⥤ BigFppfOver B S hS} {T : BigFppfOver B S hS}
    (ρ : ∀ j, V.obj j ⟶ T) (hρ : ∀ {j k : J} (f : j ⟶ k), V.map f ≫ ρ k = ρ j)
    (hmono : ∀ j, Mono ((BigFppfOver.toScheme B S hS).map (ρ j))) :
    BigFppfOver.LimitInSite V := by
  intro c hc
  obtain ⟨j₀⟩ := IsCofiltered.nonempty (C := J)
  have := Limits.mono_π_app_comp (V := underlyingDiagram V)
    (fun j ↦ (BigFppfOver.toScheme B S hS).map (ρ j))
    (fun f ↦ by rw [← hρ f]; exact ((BigFppfOver.toScheme B S hS).map_comp _ _).symm) hmono hc j₀
  exact Scheme.size_lt_of_mono_of_isStrongPrelimit B.cutoff_isStrongPrelimit
    (c.π.app j₀ ≫ (BigFppfOver.toScheme B S hS).map (ρ j₀)) T.left.property

/-- A small cofiltered diagram of affine objects has its limit in the site. -/
theorem BigFppfOver.IsSiteSmallDiagram.limitInSite {V : J ⥤ BigFppfOver B S hS}
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
    (hJ : BigFppfOver.IsSiteSmallDiagram V) : BigFppfOver.LimitInSite V := by
  rcases hJ with hJ | ⟨T, ρ, hρ, hmono⟩
  · exact fun _ hc ↦ Scheme.size_lt_of_isLimit_of_isAffine B.aleph0_lt_cutoff
      (underlyingDiagram V) hV hJ (fun j ↦ (V.obj j).left.property) hc
  · exact BigFppfOver.limitInSite_of_mono ρ hρ hmono

/-- A cofiltered diagram of affine objects has its limit in the site if its index has fewer objects
than the cutoff and the sizes of the objects have a bound below the cutoff. -/
theorem BigFppfOver.limitInSite_of_size_le (V : J ⥤ BigFppfOver B S hS)
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
    (hJ : #J < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hstage : ∀ j, ((BigFppfOver.toScheme B S hS).obj (V.obj j)).size ≤ μ) :
    BigFppfOver.LimitInSite V := fun _ hc ↦
  Scheme.size_lt_of_isLimit_of_isAffine_of_le B.aleph0_lt_cutoff (underlyingDiagram V) hV hJ hμ
    hstage hc

/-- A cofiltered diagram whose schemes have a limit in the site has a limit. -/
theorem BigFppfOver.hasLimit_of_limitInSite (V : J ⥤ BigFppfOver B S hS)
    [HasLimit (underlyingDiagram V)] (hL : BigFppfOver.LimitInSite V) : HasLimit V := by
  have := createsLimitInclusion V hL
  have : IsConnected J := IsCofiltered.isConnected J
  have : HasLimit (V ⋙ BigFppfOver.forget B S hS) := hasLimit_of_created _ B.inclusion
  exact hasLimit_of_created V (Over.forget (B.obj hS))

/-- A cofiltered diagram of affine objects with its limit in the site has a limit. -/
theorem BigFppfOver.hasLimit_of_isAffine_of_limitInSite (V : J ⥤ BigFppfOver B S hS)
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
    (hL : BigFppfOver.LimitInSite V) : HasLimit V :=
  have := hasLimit_underlyingDiagram V hV
  hasLimit_of_limitInSite V hL

/-- The scheme of the limit is the limit of the schemes, for a cofiltered diagram of affine objects
with its limit in the site. -/
theorem BigFppfOver.preservesLimit_toScheme_of_limitInSite (V : J ⥤ BigFppfOver B S hS)
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
    (hL : BigFppfOver.LimitInSite V) :
    PreservesLimit V (BigFppfOver.toScheme B S hS) := by
  have := hasLimit_underlyingDiagram V hV
  have := createsLimitInclusion V hL
  have : IsConnected J := IsCofiltered.isConnected J
  have : HasLimit (V ⋙ BigFppfOver.forget B S hS) := hasLimit_of_created _ B.inclusion
  infer_instance

/-- A cofiltered limit of affine objects with its limit in the site is affine. -/
theorem BigFppfOver.isAffine_toScheme_of_isLimit_of_limitInSite (V : J ⥤ BigFppfOver B S hS)
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
    (hL : BigFppfOver.LimitInSite V) {c : Cone V} (hc : IsLimit c) :
    IsAffine ((BigFppfOver.toScheme B S hS).obj c.pt) :=
  have := BigFppfOver.preservesLimit_toScheme_of_limitInSite V hV hL
  have : ∀ j, IsAffine ((V ⋙ BigFppfOver.toScheme B S hS).obj j) := hV
  Scheme.isAffine_of_isLimit _ (isLimitOfPreserves (BigFppfOver.toScheme B S hS) hc)

/-- A cofiltered diagram of affine objects whose index has fewer objects than the cofinality of the
cutoff has a limit. -/
theorem BigFppfOver.hasLimit_of_isAffine (V : J ⥤ BigFppfOver B S hS)
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
    (hJ : #J < B.cutoff.ord.cof) : HasLimit V :=
  BigFppfOver.hasLimit_of_isAffine_of_limitInSite V hV
    ((BigFppfOver.IsSiteSmallDiagram.of_lt_cof hJ).limitInSite hV)

/-- The scheme of the limit is the limit of the schemes, for a cofiltered diagram of affine objects
whose index has fewer objects than the cofinality of the cutoff. -/
theorem BigFppfOver.preservesLimit_toScheme (V : J ⥤ BigFppfOver B S hS)
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
    (hJ : #J < B.cutoff.ord.cof) :
    PreservesLimit V (BigFppfOver.toScheme B S hS) :=
  BigFppfOver.preservesLimit_toScheme_of_limitInSite V hV
    ((BigFppfOver.IsSiteSmallDiagram.of_lt_cof hJ).limitInSite hV)

/-- The scheme of the limit is the limit of the schemes, for a cofiltered diagram of affine objects
whose index has fewer objects than the cutoff and whose sizes have a bound below the cutoff. -/
theorem BigFppfOver.preservesLimit_toScheme_of_size_le (V : J ⥤ BigFppfOver B S hS)
    (hV : ∀ j, IsAffine ((BigFppfOver.toScheme B S hS).obj (V.obj j)))
    (hJ : #J < B.cutoff) {μ : Cardinal.{u}} (hμ : μ < B.cutoff)
    (hstage : ∀ j, ((BigFppfOver.toScheme B S hS).obj (V.obj j)).size ≤ μ) :
    PreservesLimit V (BigFppfOver.toScheme B S hS) :=
  BigFppfOver.preservesLimit_toScheme_of_limitInSite V hV
    (BigFppfOver.limitInSite_of_size_le V hV hJ hμ hstage)

end CofilteredSiteDiagram

/-! ### Systems that are small for the site -/

/-- A system of algebraic spaces is small for the site if its index has fewer objects than the
cofinality of the cutoff, and fewer morphisms between any two, or if its transition morphisms are
monomorphisms. -/
def Space.IsSiteSmall (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {I : Type u}
    [Category.{u} I] (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  (#I < B.cutoff.ord.cof ∧ ∀ i j : I, #(i ⟶ j) < B.cutoff.ord.cof) ∨
    ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (D.map f)

/-- A system is small for the site if its index has fewer objects than the cofinality of the
cutoff, and fewer morphisms between any two. -/
theorem Space.IsSiteSmall.of_lt_cof {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {I : Type u} [Category.{u} I] {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hSize : #I < B.cutoff.ord.cof)
    (hHomSize : ∀ i j : I, #(i ⟶ j) < B.cutoff.ord.cof) : Space.IsSiteSmall B S hS D :=
  Or.inl ⟨hSize, hHomSize⟩

/-- A system of monomorphisms is small for the site. -/
theorem Space.IsSiteSmall.of_mono {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {I : Type u} [Category.{u} I] {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hmono : ∀ ⦃i j : I⦄ (f : i ⟶ j), Mono (D.map f)) :
    Space.IsSiteSmall B S hS D :=
  Or.inr hmono

/-- A functor that preserves monomorphisms preserves systems that are small for the site. -/
theorem Space.IsSiteSmall.map {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {S' : Scheme.{u}} {hS' : B.Contains S'} {I : Type u} [Category.{u} I]
    {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (Φ : ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) ⥤ ((BigFppfOver B S' hS')ᵒᵖ ⥤ Type u))
    [Φ.PreservesMonomorphisms] (hb : Space.IsSiteSmall B S hS D) :
    Space.IsSiteSmall B S' hS' (D ⋙ Φ) := by
  rcases hb with h | hmono
  · exact Or.inl h
  refine .of_mono ?_
  intro i j f
  have := hmono f
  exact inferInstanceAs (Mono (Φ.map (D.map f)))

/-- A system over the opposite of a preorder with fewer elements than the cofinality of the cutoff
is small for the site. -/
theorem Space.IsSiteSmall.of_lt_cof_op {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {I : Type u} [Preorder I]
    {D : Iᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hSize : #I < B.cutoff.ord.cof) :
    Space.IsSiteSmall B S hS D :=
  .of_lt_cof
    ((Cardinal.mk_congr (Opposite.equivToOpposite (α := I))).symm.trans_lt hSize)
    fun _ _ ↦ (Cardinal.le_one_iff_subsingleton.mpr inferInstance).trans_lt
      (Cardinal.one_lt_aleph0.trans B.aleph0_lt_cutoff_cof)

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An algebraic space of finite presentation over a quasi-compact one is quasi-compact. -/
theorem isQuasiCompactSpace_of_isFinitePresentation {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Y)
    (hY : IsAlgebraicSpace B S hS Y) (hYqc : IsQuasiCompactSpace B S hS Y)
    (hf : IsFinitePresentation B S hS f) : IsQuasiCompactSpace B S hS X := by
  obtain ⟨U, q, hc, hs, he⟩ := hf.2.1 Y hY hYqc (𝟙 Y)
  let e := asIso (pullback.snd (𝟙 Y) f)
  refine ⟨U, q ≫ e.hom, hc, ?_, ?_⟩
  · exact MorphismProperty.RespectsIso.postcomp _ e.hom q hs
  · exact fun U' φ hφ ↦ MorphismProperty.RespectsIso.postcomp _ e.hom (φ ≫ q) (he U' φ hφ)

/-! ### Base changes of bounded size -/

/-- The sizes of the subobjects of an object of the site have a bound below the cutoff. -/
private theorem exists_forall_size_le_of_mono (Z : BigFppfOver B S hS) :
    ∃ μ < B.cutoff, ∀ {W : BigFppfOver B S hS} (m : yoneda.obj W ⟶ yoneda.obj Z), Mono m →
      ((BigFppfOver.toScheme B S hS).obj W).size ≤ μ := by
  refine ⟨_, Scheme.max_two_pow_mk_size_lt_of_isStrongPrelimit B.cutoff_isStrongPrelimit
    Z.left.property, fun m hm ↦ ?_⟩
  have : Mono (yoneda.preimage m) := yoneda.mono_of_mono_map (by rwa [Functor.map_preimage])
  have : Mono ((BigFppfOver.toScheme B S hS).map (yoneda.preimage m)) :=
    preserves_mono_of_preservesLimit _ _
  exact Scheme.size_le_of_mono ((BigFppfOver.toScheme B S hS).map (yoneda.preimage m))

/-- For each morphism `yoneda Z ⟶ D i₀`, the sizes of its base changes to the later stages have a
bound below the cutoff. -/
def BaseChangeSizeBounded {I : Type u} [Category.{u} I]
    (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) : Prop :=
  ∀ (i₀ : I) (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ D.obj i₀),
    ∃ μ : Cardinal.{u}, μ < B.cutoff ∧
      ∀ (k : Over i₀) (W : BigFppfOver B S hS) (p : yoneda.obj W ⟶ D.obj k.left)
        (q : yoneda.obj W ⟶ yoneda.obj Z), IsPullback p q (D.map k.hom) g →
          ((BigFppfOver.toScheme B S hS).obj W).size ≤ μ

/-- The base changes of a system of monomorphisms have bounded sizes. -/
theorem baseChangeSizeBounded_of_mono {I : Type u} [Category.{u} I]
    (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hMono : ∀ {i j : I} (f : i ⟶ j), Mono (D.map f)) : BaseChangeSizeBounded B S hS D := by
  intro _ Z _
  obtain ⟨μ, hμ, h⟩ := exists_forall_size_le_of_mono B S hS Z
  exact ⟨μ, hμ, fun k _ _ q hpq ↦
    h q (MorphismProperty.IsStableUnderBaseChange.of_isPullback hpq (hMono k.hom))⟩

/-! ### The base change of a limit -/

section BaseChangeLimits

variable {I : Type u} [Category.{u} I] (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A limit of fppf sheaves is an fppf sheaf. -/
theorem isSheaf_limit (hD : ∀ i, Presheaf.IsSheaf (BigFppfOver.topology B S hS) (D.obj i)) :
    Presheaf.IsSheaf (BigFppfOver.topology B S hS) (limit D) :=
  ObjectProperty.prop_limit _ D hD

/-- The limits of the affine base changes of a system along morphisms from affine objects are in
the site. -/
def SiteContainsBaseChangeLimits : Prop :=
  ∀ (i : I) (Z : BigAffineFppf B S hS)
    (g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z) ⟶ D.obj i)
    (W : Over i ⥤ BigAffineFppf B S hS),
    (W ⋙ (BigAffineFppf.inclusion B S hS ⋙ yoneda) ≅
      (Over.post (X := i) D ⋙ Over.pullback g) ⋙
        Over.forget (yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z))) →
    BigFppfOver.LimitInSite (W ⋙ BigAffineFppf.inclusion B S hS)

end BaseChangeLimits

section Limits

variable {I : Type u} [Category.{u} I] [IsCofiltered I]
  (D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A system that is small for the site has the limits of its affine base changes in the site. -/
theorem IsSiteSmall.siteContainsBaseChangeLimits (hb : IsSiteSmall B S hS D) :
    SiteContainsBaseChangeLimits B S hS D := by
  intro i Z g W hiso
  refine BigFppfOver.IsSiteSmallDiagram.limitInSite (fun k ↦ (W.obj k).property) ?_
  rcases hb with ⟨hSize, hHomSize⟩ | hmono
  · exact .of_lt_cof (mk_over_lt B.aleph0_lt_cutoff_cof hSize hHomSize i)
  refine BigFppfOver.IsSiteSmallDiagram.of_mono_yoneda hiso
    ((BigAffineFppf.inclusion B S hS).obj Z)
    (fun k ↦ ((Over.post (X := i) D ⋙ Over.pullback g).obj k).hom)
    (fun {k l} f ↦ Over.w ((Over.post (X := i) D ⋙ Over.pullback g).map f)) (fun k ↦ ?_)
  have : Mono (D.map k.hom) := hmono k.hom
  exact (IsPullback.of_hasPullback (D.map k.hom) g).mono_snd_of_mono

/-- The base change of a cofiltered limit along `g : T ⟶ D i` is the limit of the base changes of
the stages over `i`. -/
@[stacks 07SF "part (2)", stacks 07SH "base change of the limit is the limit of the base changes"]
noncomputable def isLimitPullbackLimitOverPost (i : I)
    {T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : T ⟶ D.obj i) :
    IsLimit ((Over.forget T).mapCone
      ((Over.pullback g).mapCone ((limit.cone D).overPost i))) := by
  letI : IsConnected (Over i) := IsCofiltered.isConnected _
  exact isLimitOfPreserves (Over.forget T)
    (isLimitOfPreserves (Over.pullback g) ((limit.isLimit D).overPost i))

/-- The projections from a cofiltered limit of algebraic spaces with affine transition morphisms
are affine, if the limits of the affine base changes are in the site. -/
@[stacks 07SF "part (1)"]
theorem isAffineHom_limitπ_of_siteContainsBaseChangeLimits
    (hconv : SiteContainsBaseChangeLimits B S hS D)
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (i : I) : IsAffineHom B S hS (limit.π D i) := by
  intro Z g
  let F := BigAffineFppf.inclusion B S hS ⋙ yoneda
  let E := (Over.post (X := i) D ⋙ Over.pullback g) ⋙
    Over.forget (yoneda.obj ((BigAffineFppf.inclusion B S hS).obj Z))
  have hess (k : Over i) : F.essImage (E.obj k) :=
    let ⟨A, _, _, h⟩ := hAffine k.hom Z g
    ⟨A, ⟨h.isoPullback⟩⟩
  let W := Functor.essImage.liftFunctor E F hess
  let hiso : W ⋙ F ≅ E := Functor.essImage.liftFunctorCompIso E F hess
  let W' := W ⋙ BigAffineFppf.inclusion B S hS
  have hW (k : Over i) : IsAffine ((BigFppfOver.toScheme B S hS).obj (W'.obj k)) :=
    (W.obj k).property
  have hL : BigFppfOver.LimitInSite W' := hconv i Z g W hiso
  have := BigFppfOver.hasLimit_of_isAffine_of_limitInSite W' hW hL
  have hy : IsLimit ((Cone.postcompose hiso.hom).obj (yoneda.mapCone (limit.cone W'))) :=
    (IsLimit.postcomposeHomEquiv hiso (yoneda.mapCone (limit.cone W'))).symm
      (isLimitOfPreserves yoneda (limit.isLimit W'))
  let e : yoneda.obj (limit W') ≅ pullback (limit.π D i) g :=
    hy.conePointUniqueUpToIso (isLimitPullbackLimitOverPost B S hS D i g)
  refine ⟨⟨limit W', BigFppfOver.isAffine_toScheme_of_isLimit_of_limitInSite W' hW hL
    (limit.isLimit W')⟩, e.hom ≫ pullback.fst _ _, yoneda.preimage (e.hom ≫ pullback.snd _ _), ?_⟩
  exact IsPullback.of_iso_pullback ⟨by rw [Functor.map_preimage]; simp [pullback.condition]⟩
    e rfl (by rw [Functor.map_preimage])

/-- The projections from a cofiltered limit of algebraic spaces with affine transition morphisms
are affine, if the system is small for the site. -/
@[stacks 07SF "part (1)", sga "3 XI 4.3" "partial"]
theorem isAffineHom_limitπ_of_isSiteSmall (hb : IsSiteSmall B S hS D)
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (i : I) : IsAffineHom B S hS (limit.π D i) :=
  isAffineHom_limitπ_of_siteContainsBaseChangeLimits B S hS D
    (IsSiteSmall.siteContainsBaseChangeLimits B S hS D hb) hAffine i

/-- The projections from a cofiltered limit of algebraic spaces with affine transition morphisms
are affine, if the index has fewer objects than the cofinality of the cutoff, and fewer morphisms
between any two. -/
@[stacks 07SF "part (1)"]
theorem isAffineHom_limitπ (hSize : #I < B.cutoff.ord.cof)
    (hHomSize : ∀ i j : I, #(i ⟶ j) < B.cutoff.ord.cof)
    (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
    (i : I) : IsAffineHom B S hS (limit.π D i) :=
  isAffineHom_limitπ_of_isSiteSmall B S hS D (.of_lt_cof hSize hHomSize) hAffine i

end Limits

end Space

end AlgebraicGeometry
