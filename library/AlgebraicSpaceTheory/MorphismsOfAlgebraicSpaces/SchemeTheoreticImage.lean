/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/SchemeTheoreticImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ZeroScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace

/-!
# Scheme-theoretic images of morphisms of algebraic spaces

The scheme-theoretic image of `f : X ⟶ Y` is the smallest closed subspace of `Y` through which `f`
factors, constructed as the intersection of all of them.

## Main definitions

* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor`,
  `AlgebraicGeometry.Space.schemeTheoreticImage`: **Stacks 082X**, the scheme-theoretic image, as a
  subfunctor and as a closed subspace.
* `AlgebraicGeometry.Space.toSchemeTheoreticImage`: the factorization of `f`.
* `AlgebraicGeometry.Space.schemeTheoreticImageMap`: **Stacks 0CP2**, the morphism of images induced
  by a commutative square.

## Main results

* `AlgebraicGeometry.Space.isClosedSubspace_schemeTheoreticImageSubfunctor`,
  `AlgebraicGeometry.Space.range_le_schemeTheoreticImageSubfunctor`,
  `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_le`: **Stacks 082X**, it is the smallest
  closed subspace containing the range of `f`.
* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_eq_reducedClosedSubspace`: **Stacks 0830,
  (1)**, for a reduced source it is the reduced closed subspace on the closure of the image on
  points.
* `AlgebraicGeometry.Space.schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale`: **Stacks 0830,
  (2)**, for a reduced source it commutes with étale base change.

## References

* [Stacks Project, Tag 082X](https://stacks.math.columbia.edu/tag/082X)
* [Stacks Project, Tag 082Y](https://stacks.math.columbia.edu/tag/082Y)
* [Stacks Project, Tag 0830](https://stacks.math.columbia.edu/tag/0830)
* [Stacks Project, Tag 0CP2](https://stacks.math.columbia.edu/tag/0CP2)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The scheme-theoretic image -/

section Image

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 082X, 082Y.** The scheme-theoretic image of `f : X ⟶ Y`: the intersection of all closed
subspaces of `Y` that contain the range of `f`. -/
@[stacks 082X "underlying subfunctor construction", stacks 082Y "the scheme-theoretic image"]
def schemeTheoreticImageSubfunctor (f : X ⟶ Y) : Subfunctor Y :=
  sInf {Z : Subfunctor Y | IsClosedSubspace B S hS Z ∧ Subfunctor.range f ≤ Z}

/-- **Stacks 082X.** A morphism factors through its scheme-theoretic image. -/
@[stacks 082X "the morphism factors through the image"]
theorem range_le_schemeTheoreticImageSubfunctor (f : X ⟶ Y) :
    Subfunctor.range f ≤ schemeTheoreticImageSubfunctor B S hS f :=
  le_sInf fun _ hZ ↦ hZ.2

/-- **Stacks 082X.** The scheme-theoretic image is contained in every closed subspace through which
the morphism factors. -/
@[stacks 082X "minimality of the image"]
theorem schemeTheoreticImageSubfunctor_le (f : X ⟶ Y) {Z : Subfunctor Y}
    (hZ : IsClosedSubspace B S hS Z) (hfZ : Subfunctor.range f ≤ Z) :
    schemeTheoreticImageSubfunctor B S hS f ≤ Z :=
  sInf_le ⟨hZ, hfZ⟩

/-- **Stacks 082X.** The scheme-theoretic image is a closed subspace. -/
@[stacks 082X "the image is a closed subspace"]
theorem isClosedSubspace_schemeTheoreticImageSubfunctor (f : X ⟶ Y)
    (hY : IsAlgebraicSpace B S hS Y) :
    IsClosedSubspace B S hS (schemeTheoreticImageSubfunctor B S hS f) :=
  isClosedSubspace_sInf B S hS hY _ fun _ hZ ↦ hZ.1

/-- The scheme-theoretic image as a term of `ClosedSubspaces`. -/
def schemeTheoreticImage (f : X ⟶ Y) (hY : IsAlgebraicSpace B S hS Y) :
    ClosedSubspaces B S hS Y :=
  ⟨schemeTheoreticImageSubfunctor B S hS f,
    isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hY⟩

/-- The factorization of a morphism through its scheme-theoretic image. -/
def toSchemeTheoreticImage (f : X ⟶ Y) :
    X ⟶ (schemeTheoreticImageSubfunctor B S hS f).toFunctor :=
  Subfunctor.lift f (range_le_schemeTheoreticImageSubfunctor B S hS f)

/-- The factorization of `f` through its scheme-theoretic image, followed by the inclusion, is `f`.
-/
@[simp]
theorem toSchemeTheoreticImage_ι (f : X ⟶ Y) :
    toSchemeTheoreticImage B S hS f ≫ (schemeTheoreticImageSubfunctor B S hS f).ι = f :=
  Subfunctor.lift_ι _ _

end Image

/-! ### Functoriality of the scheme-theoretic image -/

section Functoriality

variable {X₁ Y₁ X₂ Y₂ : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f₁ : X₁ ⟶ Y₁} {f₂ : X₂ ⟶ Y₂} {p : X₁ ⟶ X₂} {q : Y₁ ⟶ Y₂}

/-- In a commutative square, the range of `f₁` lies in the inverse image of the scheme-theoretic
image of `f₂`. -/
theorem range_le_preimage_schemeTheoreticImageSubfunctor (hsq : f₁ ≫ q = p ≫ f₂) :
    Subfunctor.range f₁ ≤ (schemeTheoreticImageSubfunctor B S hS f₂).preimage q := by
  rintro U x ⟨y, rfl⟩
  change q.app U (f₁.app U y) ∈ (schemeTheoreticImageSubfunctor B S hS f₂).obj U
  rw [show q.app U (f₁.app U y) = f₂.app U (p.app U y) by
    simpa using congrArg (fun k : X₁ ⟶ Y₂ ↦ k.app U y) hsq]
  exact range_le_schemeTheoreticImageSubfunctor B S hS f₂ U ⟨_, rfl⟩

/-- In a commutative square, the scheme-theoretic image of `f₁` lies in the inverse image of that of
`f₂`. -/
theorem schemeTheoreticImageSubfunctor_le_preimage (hY₁ : IsAlgebraicSpace B S hS Y₁)
    (hY₂ : IsAlgebraicSpace B S hS Y₂) (hsq : f₁ ≫ q = p ≫ f₂) :
    schemeTheoreticImageSubfunctor B S hS f₁ ≤
      (schemeTheoreticImageSubfunctor B S hS f₂).preimage q :=
  schemeTheoreticImageSubfunctor_le B S hS f₁
    (isClosedSubspace_preimage B S hS q _ hY₂ hY₁
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f₂ hY₂))
    (range_le_preimage_schemeTheoreticImageSubfunctor B S hS hsq)

/-- **Stacks 0CP2.** The morphism of scheme-theoretic images induced by a commutative square. -/
@[stacks 0CP2 "the induced morphism of scheme-theoretic images"]
def schemeTheoreticImageMap (hY₁ : IsAlgebraicSpace B S hS Y₁)
    (hY₂ : IsAlgebraicSpace B S hS Y₂) (hsq : f₁ ≫ q = p ≫ f₂) :
    (schemeTheoreticImageSubfunctor B S hS f₁).toFunctor ⟶
      (schemeTheoreticImageSubfunctor B S hS f₂).toFunctor :=
  Subfunctor.homOfLe (schemeTheoreticImageSubfunctor_le_preimage B S hS hY₁ hY₂ hsq) ≫
    (schemeTheoreticImageSubfunctor B S hS f₂).fromPreimage q

/-- **Stacks 0CP2**, the right square. The induced morphism of scheme-theoretic images commutes with
the inclusions. -/
@[stacks 0CP2 "the right square"]
theorem schemeTheoreticImageMap_ι (hY₁ : IsAlgebraicSpace B S hS Y₁)
    (hY₂ : IsAlgebraicSpace B S hS Y₂) (hsq : f₁ ≫ q = p ≫ f₂) :
    schemeTheoreticImageMap B S hS hY₁ hY₂ hsq ≫
        (schemeTheoreticImageSubfunctor B S hS f₂).ι =
      (schemeTheoreticImageSubfunctor B S hS f₁).ι ≫ q := by
  rw [schemeTheoreticImageMap, Category.assoc, Subfunctor.fromPreimage_ι,
    ← Category.assoc, Subfunctor.homOfLe_ι]

/-- **Stacks 0CP2**, the left square. A morphism of scheme-theoretic images that commutes with the
inclusions commutes with the factorizations. -/
@[stacks 0CP2 "the left square"]
theorem toSchemeTheoreticImage_comp_schemeTheoreticImageMap (hsq : f₁ ≫ q = p ≫ f₂)
    (h : (schemeTheoreticImageSubfunctor B S hS f₁).toFunctor ⟶
      (schemeTheoreticImageSubfunctor B S hS f₂).toFunctor)
    (hh : h ≫ (schemeTheoreticImageSubfunctor B S hS f₂).ι =
      (schemeTheoreticImageSubfunctor B S hS f₁).ι ≫ q) :
    toSchemeTheoreticImage B S hS f₁ ≫ h = p ≫ toSchemeTheoreticImage B S hS f₂ := by
  refine (cancel_mono (schemeTheoreticImageSubfunctor B S hS f₂).ι).1 ?_
  rw [Category.assoc, hh, ← Category.assoc, toSchemeTheoreticImage_ι, Category.assoc,
    toSchemeTheoreticImage_ι]
  exact hsq

end Functoriality

/-! ### The scheme-theoretic image of a reduced algebraic space -/

section Reduced

attribute [local instance] pointTopology

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A morphism that factors through a subfunctor has its range in it. -/
private theorem range_le_of_comp_ι_eq {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {Z : Subfunctor G}
    {f : F ⟶ G} (g : F ⟶ Z.toFunctor) (hg : g ≫ Z.ι = f) : Subfunctor.range f ≤ Z := by
  simpa only [hg, Subfunctor.range_ι] using Subfunctor.range_comp_le g Z.ι

/-- The points of the scheme-theoretic image contain the closure of the image of `f` on points. -/
theorem closure_range_pointsMap_subset_range_pointsMap_schemeTheoreticImage (f : X ⟶ Y)
    (hY : IsAlgebraicSpace B S hS Y) :
    closure (Set.range (pointsMap B S hS X f)) ⊆
      Set.range (pointsMap B S hS (schemeTheoreticImageSubfunctor B S hS f).toFunctor
        (schemeTheoreticImageSubfunctor B S hS f).ι) := by
  refine closure_minimal ?_ (isClosed_range_pointsMap_of_isClosedImmersion B S hS hY _
    (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hY).2)
  conv_lhs => rw [← toSchemeTheoreticImage_ι B S hS f,
    pointsMap_comp B S hS X (toSchemeTheoreticImage B S hS f)
      (schemeTheoreticImageSubfunctor B S hS f).ι]
  exact Set.range_comp_subset_range _ _

/-- Let `X` be reduced. A reduced closed subspace of `Y` whose set of points is the closure of the
image of `f : X ⟶ Y` is the scheme-theoretic image of `f`. -/
theorem schemeTheoreticImageSubfunctor_eq_of_isReduced_of_range_pointsMap_eq (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hXred : HasEtaleLocalProperty B S hS X (fun W : Scheme.{u} ↦ IsReduced W))
    {Z : Subfunctor Y} (hZ : IsClosedSubspace B S hS Z)
    (hZred : HasEtaleLocalProperty B S hS Z.toFunctor (fun W : Scheme.{u} ↦ IsReduced W))
    (hZT : Set.range (pointsMap B S hS Z.toFunctor Z.ι) =
      closure (Set.range (pointsMap B S hS X f))) :
    schemeTheoreticImageSubfunctor B S hS f = Z := by
  refine le_antisymm ?_ ?_
  · obtain ⟨g, hg⟩ := (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS hY hX
      Z hZ hXred f).2 (by rw [hZT]; exact subset_closure)
    exact schemeTheoreticImageSubfunctor_le B S hS f hZ (range_le_of_comp_ι_eq B S hS g hg)
  · obtain ⟨g, hg⟩ := (exists_lift_closedSubspace_iff_pointsMap_range_subset B S hS hY hZ.1
      (schemeTheoreticImageSubfunctor B S hS f)
      (isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hY) hZred Z.ι).2
      (by
        rw [hZT]
        exact closure_range_pointsMap_subset_range_pointsMap_schemeTheoreticImage B S hS f hY)
    simpa only [Subfunctor.range_ι] using range_le_of_comp_ι_eq B S hS g hg

/-- **Stacks 0830, (1).** The scheme-theoretic image of a morphism from a reduced algebraic space is
the reduced closed subspace on the closure of its image on points. -/
@[stacks 0830 "part (1): the image is the reduced induced structure on the closure"]
theorem schemeTheoreticImageSubfunctor_eq_reducedClosedSubspace (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hXred : HasEtaleLocalProperty B S hS X (fun W : Scheme.{u} ↦ IsReduced W)) :
    schemeTheoreticImageSubfunctor B S hS f =
      reducedClosedSubspace B S hS Y hY
        (closure (Set.range (pointsMap B S hS X f))) isClosed_closure :=
  schemeTheoreticImageSubfunctor_eq_of_isReduced_of_range_pointsMap_eq B S hS f hX hY hXred
    (isClosedSubspace_reducedClosedSubspace B S hS Y hY _ isClosed_closure)
    (hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS Y hY _ isClosed_closure)
    (range_pointsMap_ι_reducedClosedSubspace B S hS Y hY _ isClosed_closure)

/-- An étale local property of schemes passes from an algebraic space to every algebraic space étale
over it. -/
theorem hasEtaleLocalProperty_of_isEtale {P : ObjectProperty Scheme.{u}}
    [P.IsLocal Scheme.etalePrecoverage] {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hG : IsAlgebraicSpace B S hS G) {h : F ⟶ G}
    (hh : IsEtale B S hS h) (hP : HasEtaleLocalProperty B S hS G P) :
    HasEtaleLocalProperty B S hS F P :=
  (exists_atlas_iff_forall_etale B S hS F P hF).2 fun W φ hφ ↦
    (exists_atlas_iff_forall_etale B S hS G P hG).1 hP W (φ ≫ h) (hh W φ hφ)

/-- In a cartesian square of algebraic spaces, the base change of an étale morphism is étale. -/
private theorem isEtale_fst_of_isPullback {P V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hP : IsAlgebraicSpace B S hS P) (hX : IsAlgebraicSpace B S hS X)
    (hV : IsAlgebraicSpace B S hS V) (hY : IsAlgebraicSpace B S hS Y)
    {p : P ⟶ X} {q : P ⟶ V} {f : X ⟶ Y} {g : V ⟶ Y} (sq : IsPullback p q f g)
    (hg : IsEtale B S hS g) : IsEtale B S hS p :=
  isEtale_of_isPullback B S hS _ _ _ _
    (show IsPullback
        (ObjectProperty.homMk p : (⟨P, hP⟩ : AlgebraicSpaces B S hS) ⟶ ⟨X, hX⟩)
        (ObjectProperty.homMk q : _ ⟶ ⟨V, hV⟩) (ObjectProperty.homMk f : _ ⟶ ⟨Y, hY⟩)
        (ObjectProperty.homMk g : (⟨V, hV⟩ : AlgebraicSpaces B S hS) ⟶ ⟨Y, hY⟩) from
      IsPullback.of_map_of_faithful
        (F := ObjectProperty.ι (fun T : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u ↦
          IsAlgebraicSpace B S hS T)) sq).flip hg

/-- **Stacks 0830, (2).** The scheme-theoretic image of a morphism from a reduced algebraic space
commutes with étale base change: that of `X ×[Y] V ⟶ V` is the inverse image of that of `f`. -/
@[stacks 0830 "part (2): compatibility with étale base change of the target"]
theorem schemeTheoreticImageSubfunctor_pullback_snd_of_isEtale
    {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : V ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hV : IsAlgebraicSpace B S hS V)
    (hXred : HasEtaleLocalProperty B S hS X (fun W : Scheme.{u} ↦ IsReduced W))
    (hg : IsEtale B S hS g) :
    schemeTheoreticImageSubfunctor B S hS (pullback.snd f g) =
      (schemeTheoreticImageSubfunctor B S hS f).preimage g := by
  have hXV : IsAlgebraicSpace B S hS (pullback f g) :=
    isAlgebraicSpace_pullback B S hS f g hX hV hY
  have hsq : IsPullback (pullback.fst f g) (pullback.snd f g) f g := IsPullback.of_hasPullback f g
  have hXVred := hasEtaleLocalProperty_of_isEtale B S hS hXV hX
    (isEtale_fst_of_isPullback B S hS hXV hX hV hY hsq hg) hXred
  have hZ := isClosedSubspace_schemeTheoreticImageSubfunctor B S hS f hY
  have hZ' := isClosedSubspace_preimage B S hS g _ hY hV hZ
  have hZeq := schemeTheoreticImageSubfunctor_eq_reducedClosedSubspace B S hS f hX hY hXred
  have hZred : HasEtaleLocalProperty B S hS (schemeTheoreticImageSubfunctor B S hS f).toFunctor
      (fun W : Scheme.{u} ↦ IsReduced W) := by
    rw [hZeq]
    exact hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS Y hY _ isClosed_closure
  have hZrange : Set.range (pointsMap B S hS _ (schemeTheoreticImageSubfunctor B S hS f).ι) =
      closure (Set.range (pointsMap B S hS X f)) := by
    rw [hZeq]
    exact range_pointsMap_ι_reducedClosedSubspace B S hS Y hY _ isClosed_closure
  refine schemeTheoreticImageSubfunctor_eq_of_isReduced_of_range_pointsMap_eq B S hS _ hXV hV hXVred
    hZ' (hasEtaleLocalProperty_of_isEtale B S hS hZ'.1 hZ.1 (isEtale_fst_of_isPullback B S hS hZ'.1
      hZ.1 hV hY (Subfunctor.isPullback_preimage g _) hg) hZred) ?_
  rw [← preimage_range_pointsMap_of_isPullback B S hS (Subfunctor.isPullback_preimage g _), hZrange,
    (isOpenMap_pointsMap_of_isEtale B S hS g hV hY hg).preimage_closure_eq_closure_preimage
      (continuous_pointsMap B S hS g), preimage_range_pointsMap_of_isPullback B S hS hsq]

end Reduced

end AlgebraicGeometry.Space

end
