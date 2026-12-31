/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/InvariantSpectrum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankFpqcDescent
public import SchemeTheory.GroupoidSchemes.Stabilizer.AffineBasis
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank

/-!
# The invariant spectrum of an affine groupoid scheme and its base changes

Let `G` be a groupoid scheme with affine object and arrow schemes and with finite locally free
source and target. Its object and arrow schemes are schemes over the spectrum of the ring `C`
of invariant functions, through the canonical morphisms `objectsToInvariantSpectrum` and
`arrowsToInvariantSpectrum`. Extending the invariant ring along `C ⟶ C'` makes the object and
arrow rings `A ⊗[C] C'` and `B ⊗[C] C'`, and this file records the coordinate rings, the
structure maps as homomorphisms of algebras over `C`, and the data of a base-changed groupoid.

## Main definitions

* `AlgebraicGeometry.GroupoidScheme.objectsToInvariantSpectrum` and
  `AlgebraicGeometry.GroupoidScheme.arrowsToInvariantSpectrum`: the structure morphisms over the
  spectrum of the invariant ring.
* `AlgebraicGeometry.GroupoidScheme.objectRingBaseChange` and
  `AlgebraicGeometry.GroupoidScheme.arrowRingBaseChange`: the object and arrow rings after
  extension of the invariant ring.
* `AlgebraicGeometry.GroupoidScheme.sourceAlgHom` and
  `AlgebraicGeometry.GroupoidScheme.targetAlgHom`: the source and target maps as homomorphisms
  of algebras over the invariant ring.
* `AlgebraicGeometry.GroupoidScheme.AffineInvariantBaseChange`: the base-changed groupoid with
  its specified tensor-product presentations and its ring of invariant functions.
* `AlgebraicGeometry.GroupoidScheme.AffineInvariantBaseChange.objectRingEquiv` and
  `AlgebraicGeometry.GroupoidScheme.AffineInvariantBaseChange.arrowRingEquiv`: the coordinates of
  the base-changed groupoid.

## References

* [Stacks Project, Tag 03BK](https://stacks.math.columbia.edu/tag/03BK)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits DCAG.Groupoids DCAG.Morphisms
open scoped TensorProduct

noncomputable section

universe u

namespace AlgebraicGeometry.GroupoidScheme

/-! ### Coordinate rings after extension of the invariant ring -/

/-- The coordinate ring of the object scheme after extension of the invariant ring. -/
abbrev objectRingBaseChange {S : Scheme.{u}} (G : GroupoidScheme S) (C' : Type u) [CommRing C']
    [Algebra (invariantRing G) C'] :=
  Γ(G.objects.left, ⊤) ⊗[invariantRing G] C'

/-- The invariant ring acts on the arrow ring through the source map. -/
@[instance_reducible]
def invariantRingAlgebraArrow {S : Scheme.{u}} (G : GroupoidScheme S) :
    Algebra (invariantRing G) Γ(G.arrows.left, ⊤) :=
  (RingHom.comp (sourceMap G) (invariantRing G).subtype).toAlgebra

/-- The coordinate ring of the arrow scheme after extension of the invariant ring. -/
abbrev arrowRingBaseChange {S : Scheme.{u}} (G : GroupoidScheme S) (C' : Type u) [CommRing C']
    [Algebra (invariantRing G) C'] :=
  letI := invariantRingAlgebraArrow G
  Γ(G.arrows.left, ⊤) ⊗[invariantRing G] C'

/-- The specified `C'`-scheme `Spec (A ⊗[C] C')`. -/
abbrev objectSchemeBaseChange {S : Scheme.{u}} (G : GroupoidScheme S) (C' : Type u) [CommRing C']
    [Algebra (invariantRing G) C'] : Over (Spec (.of C')) :=
  Over.mk (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight :
      C' →ₐ[invariantRing G] objectRingBaseChange G C').toRingHom))

/-- The specified `C'`-scheme `Spec (B ⊗[C] C')`. -/
abbrev arrowSchemeBaseChange {S : Scheme.{u}} (G : GroupoidScheme S) (C' : Type u) [CommRing C']
    [Algebra (invariantRing G) C'] : Over (Spec (.of C')) :=
  letI := invariantRingAlgebraArrow G
  Over.mk (Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight :
      C' →ₐ[invariantRing G] arrowRingBaseChange G C').toRingHom))

/-- The source map, as a homomorphism of algebras over the invariant ring. -/
def sourceAlgHom {S : Scheme.{u}} (G : GroupoidScheme S) :=
  letI := invariantRingAlgebraArrow G
  ({ toRingHom := sourceMap G
     commutes' := fun _ ↦ rfl } :
    Γ(G.objects.left, ⊤) →ₐ[invariantRing G] Γ(G.arrows.left, ⊤))

/-- The target map, as a homomorphism of algebras over the invariant ring. -/
def targetAlgHom {S : Scheme.{u}} (G : GroupoidScheme S) :=
  letI := invariantRingAlgebraArrow G
  ({ toRingHom := targetMap G
     commutes' := fun c ↦ c.property.symm } :
    Γ(G.objects.left, ⊤) →ₐ[invariantRing G] Γ(G.arrows.left, ⊤))

/-! ### The structure morphisms to the invariant spectrum -/

/-- The canonical morphism from the object scheme to the spectrum of the invariant ring. -/
def objectsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.objects.left ⟶ Spec (.of (invariantRing G)) :=
  G.objects.left.toSpecΓ ≫ Spec.map (CommRingCat.ofHom (invariantRing G).subtype)

/-- The canonical morphism from the arrow scheme to the spectrum of the invariant ring. -/
def arrowsToInvariantSpectrum {S : Scheme.{u}} (G : GroupoidScheme S) :
    G.arrows.left ⟶ Spec (.of (invariantRing G)) :=
  G.source.left ≫ objectsToInvariantSpectrum G

/-- The morphism of affine schemes associated to an extension of the invariant ring. -/
def invariantSpectrumMap {S : Scheme.{u}} (G : GroupoidScheme S) (C' : Type u) [CommRing C']
    [Algebra (invariantRing G) C'] :
    Spec (.of C') ⟶ Spec (.of (invariantRing G)) :=
  Spec.map (CommRingCat.ofHom (algebraMap (invariantRing G) C'))

/-! ### The base-changed groupoid -/

/-- The affine groupoid obtained by extending the object and arrow rings from the invariant
ring. The compatibility fields make the displayed affine presentations canonical, rather than
merely asserting that isomorphic schemes exist. -/
structure AffineInvariantBaseChange {S : Scheme.{u}} (G : GroupoidScheme S) (C' : Type u)
    [CommRing C'] [Algebra (invariantRing G) C'] where
  /-- The base-changed groupoid scheme over `Spec C'`. -/
  groupoid : GroupoidScheme (Spec (.of C'))
  /-- The identification of its object scheme with `Spec (A ⊗[C] C')`. -/
  objectsIso : groupoid.objects.left ≅ Spec (.of (objectRingBaseChange G C'))
  /-- The identification of its arrow scheme with `Spec (B ⊗[C] C')`. -/
  arrowsIso : groupoid.arrows.left ≅ Spec (.of (arrowRingBaseChange G C'))
  objectsIso_over : objectsIso.hom ≫ (objectSchemeBaseChange G C').hom = groupoid.objects.hom
  arrowsIso_over : arrowsIso.hom ≫ (arrowSchemeBaseChange G C').hom = groupoid.arrows.hom
  /-- The projection to the object scheme of `G`. -/
  objectsProjection : groupoid.objects.left ⟶ G.objects.left
  /-- The projection to the arrow scheme of `G`. -/
  arrowsProjection : groupoid.arrows.left ⟶ G.arrows.left
  objects_isPullback : IsPullback objectsProjection groupoid.objects.hom
    (objectsToInvariantSpectrum G) (invariantSpectrumMap G C')
  arrows_isPullback : IsPullback arrowsProjection groupoid.arrows.hom
    (arrowsToInvariantSpectrum G) (invariantSpectrumMap G C')
  projection_source : arrowsProjection ≫ G.source.left =
    groupoid.source.left ≫ objectsProjection
  projection_target : arrowsProjection ≫ G.target.left =
    groupoid.target.left ≫ objectsProjection
  projection_identity : objectsProjection ≫ G.identity.left =
    groupoid.identity.left ≫ arrowsProjection
  projection_inverse : arrowsProjection ≫ G.inverse.left =
    groupoid.inverse.left ≫ arrowsProjection
  /-- The projection on the schemes of composable arrows. -/
  composableProjection : (pullback groupoid.source groupoid.target).left ⟶
    (pullback G.source G.target).left
  composableProjection_fst : composableProjection ≫ (pullback.fst G.source G.target).left =
    (pullback.fst groupoid.source groupoid.target).left ≫ arrowsProjection
  composableProjection_snd : composableProjection ≫ (pullback.snd G.source G.target).left =
    (pullback.snd groupoid.source groupoid.target).left ≫ arrowsProjection
  projection_comp : groupoid.comp.left ≫ arrowsProjection =
    composableProjection ≫ G.comp.left
  baseRingMap_invariant : ∀ x : C',
    sourceMap groupoid (((Scheme.ΓSpecIso (.of C')).inv ≫ groupoid.objects.hom.appTop).hom x) =
      targetMap groupoid
        (((Scheme.ΓSpecIso (.of C')).inv ≫ groupoid.objects.hom.appTop).hom x)
  source_eq : groupoid.source.left = arrowsIso.hom ≫
    Spec.map (CommRingCat.ofHom
      (letI := invariantRingAlgebraArrow G
      (Algebra.TensorProduct.map (sourceAlgHom G) (AlgHom.id _ C')).toRingHom)) ≫
    objectsIso.inv
  target_eq : groupoid.target.left = arrowsIso.hom ≫
    Spec.map (CommRingCat.ofHom
      (letI := invariantRingAlgebraArrow G
      (Algebra.TensorProduct.map (targetAlgHom G) (AlgHom.id _ C')).toRingHom)) ≫
    objectsIso.inv
  source_isFiniteLocallyFree : IsFiniteLocallyFree groupoid.source.left
  target_isFiniteLocallyFree : IsFiniteLocallyFree groupoid.target.left

namespace AffineInvariantBaseChange

variable {S : Scheme.{u}} {G : GroupoidScheme S} {C' : Type u} [CommRing C']
  [Algebra (invariantRing G) C']

/-- The ring of invariant functions of the base-changed groupoid. -/
abbrev invariantFunctions (G' : AffineInvariantBaseChange G C') :=
  invariantRing G'.groupoid

/-- The canonical map from the new base ring to the invariant functions of the base-changed
groupoid, obtained from the structure morphism of its object scheme. -/
def canonicalMapToInvariantFunctions (G' : AffineInvariantBaseChange G C') :
    C' →+* G'.invariantFunctions :=
  RingHom.codRestrict ((Scheme.ΓSpecIso (.of C')).inv ≫ G'.groupoid.objects.hom.appTop).hom
    (invariantRing G'.groupoid) G'.baseRingMap_invariant

/-! ### Coordinates of the base-changed groupoid -/

/-- A morphism of affine schemes that is `Spec.map φ` for given presentations of its source and
target acts on global functions by `φ`. -/
private theorem ΓSpecIso_hom_appTop_inv_appTop {X Y : Scheme.{u}} {R T : CommRingCat.{u}}
    (eX : X ≅ Spec T) (eY : Y ≅ Spec R) (φ : R ⟶ T) (f : X ⟶ Y)
    (hf : f = eX.hom ≫ Spec.map φ ≫ eY.inv) (x : Γ(Y, ⊤)) :
    (Scheme.ΓSpecIso T).hom.hom (eX.inv.appTop.hom (f.appTop.hom x)) =
      φ.hom ((Scheme.ΓSpecIso R).hom.hom (eY.inv.appTop.hom x)) := by
  have h : f.appTop ≫ eX.inv.appTop ≫ (Scheme.ΓSpecIso T).hom =
      eY.inv.appTop ≫ (Scheme.ΓSpecIso R).hom ≫ φ := by
    rw [← Scheme.ΓSpecIso_naturality, ← Scheme.Hom.comp_appTop_assoc,
      ← Scheme.Hom.comp_appTop_assoc, hf, Iso.inv_hom_id_assoc]
  exact congrArg (fun k ↦ k.hom x) h

/-- The global functions on the object scheme of a base-changed groupoid, identified with
`A ⊗[C] C'`. -/
def objectRingEquiv (G' : AffineInvariantBaseChange G C') :
    Γ(G'.groupoid.objects.left, ⊤) ≃+* objectRingBaseChange G C' :=
  (asIso (Scheme.Γ.map G'.objectsIso.inv.op)).commRingCatIsoToRingEquiv.trans
    (Scheme.ΓSpecIso (.of (objectRingBaseChange G C'))).commRingCatIsoToRingEquiv

/-- The global functions on the arrow scheme of a base-changed groupoid, identified with
`B ⊗[C] C'`. -/
def arrowRingEquiv (G' : AffineInvariantBaseChange G C') :
    Γ(G'.groupoid.arrows.left, ⊤) ≃+* arrowRingBaseChange G C' :=
  (asIso (Scheme.Γ.map G'.arrowsIso.inv.op)).commRingCatIsoToRingEquiv.trans
    (Scheme.ΓSpecIso (.of (arrowRingBaseChange G C'))).commRingCatIsoToRingEquiv

/-- In coordinates, the source map of a base-changed groupoid is the scalar extension of the
source map of `G`. -/
theorem arrowRingEquiv_sourceMap (G' : AffineInvariantBaseChange G C')
    (x : Γ(G'.groupoid.objects.left, ⊤)) :
    letI := invariantRingAlgebraArrow G
    G'.arrowRingEquiv (sourceMap G'.groupoid x) =
      Algebra.TensorProduct.map (sourceAlgHom G) (AlgHom.id (invariantRing G) C')
        (G'.objectRingEquiv x) :=
  ΓSpecIso_hom_appTop_inv_appTop G'.arrowsIso G'.objectsIso _ _ G'.source_eq x

/-- In coordinates, the target map of a base-changed groupoid is the scalar extension of the
target map of `G`. -/
theorem arrowRingEquiv_targetMap (G' : AffineInvariantBaseChange G C')
    (x : Γ(G'.groupoid.objects.left, ⊤)) :
    letI := invariantRingAlgebraArrow G
    G'.arrowRingEquiv (targetMap G'.groupoid x) =
      Algebra.TensorProduct.map (targetAlgHom G) (AlgHom.id (invariantRing G) C')
        (G'.objectRingEquiv x) :=
  ΓSpecIso_hom_appTop_inv_appTop G'.arrowsIso G'.objectsIso _ _ G'.target_eq x

/-- In coordinates, the canonical map from the new base ring to the invariant functions is the
inclusion of the right tensor factor. -/
theorem objectRingEquiv_canonicalMapToInvariantFunctions (G' : AffineInvariantBaseChange G C')
    (d : C') :
    G'.objectRingEquiv (G'.canonicalMapToInvariantFunctions d).val =
      Algebra.TensorProduct.includeRight d := by
  have h := ΓSpecIso_hom_appTop_inv_appTop G'.objectsIso (Iso.refl (Spec (.of C')))
    (CommRingCat.ofHom (Algebra.TensorProduct.includeRight :
      C' →ₐ[invariantRing G] objectRingBaseChange G C').toRingHom) G'.groupoid.objects.hom
    (by rw [← G'.objectsIso_over, Iso.refl_inv, Category.comp_id]; rfl)
    ((Scheme.ΓSpecIso (.of C')).inv.hom d)
  refine h.trans (congrArg (Algebra.TensorProduct.includeRight :
    C' →ₐ[invariantRing G] objectRingBaseChange G C') ?_)
  simp

/-- The square of coordinate rings over the source map of a base-changed groupoid is
cocartesian. -/
theorem isPushout_sourceMap (G' : AffineInvariantBaseChange G C') :
    letI := invariantRingAlgebraArrow G
    IsPushout (CommRingCat.ofHom (sourceMap G'.groupoid))
      (CommRingCat.ofHom G'.objectRingEquiv.toRingHom)
      (CommRingCat.ofHom G'.arrowRingEquiv.toRingHom)
      (CommRingCat.ofHom (Algebra.TensorProduct.map (sourceAlgHom G)
        (AlgHom.id (invariantRing G) C')).toRingHom) := by
  let := invariantRingAlgebraArrow G
  change IsPushout _ G'.objectRingEquiv.toCommRingCatIso.hom
    G'.arrowRingEquiv.toCommRingCatIso.hom _
  refine IsPushout.of_vert_isIso ⟨?_⟩
  ext x
  exact arrowRingEquiv_sourceMap G' x

end AffineInvariantBaseChange

end AlgebraicGeometry.GroupoidScheme

end

end
