/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/MoreMorphisms/RegularMorphism/Characterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.MoreOnAlgebra.RegularRingHom
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.MoreOnMorphisms.FibreLocalRing
public import SchemeTheory.MoreOnMorphisms.RegularMorphism.FppfLocalTarget
public import SchemeTheory.MoreOnMorphisms.RegularMorphism.SmoothLocalSource

/-!
# Characterizations of regular morphisms

Let `f : X ⟶ Y` be a morphism with locally Noetherian fibres.

## Main results

* `AlgebraicGeometry.Scheme.Hom.regular_tfae`: `f` is regular if and only if it is flat with
  geometrically regular fibres, if and only if `Γ(Y, V) → Γ(X, U)` is a regular ring homomorphism
  for all affine opens `U` and `V` with `f(U) ⊆ V`, if and only if one of these holds on open
  coverings.
* `AlgebraicGeometry.isRegularAt_iff_of_comp_eq`: regularity at a point is invariant under open
  immersions.

## References

* [Stacks Project, Tag 07R8](https://stacks.math.columbia.edu/tag/07R8)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-- Let `i ≫ f = g ≫ j` with open immersions `i` and `j`.  Then the fibre of `g` over `s` is an open
subscheme of the fibre of `f` over `j s`. -/
private lemma exists_isOpenImmersion_fiber {X S U V : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ V)
    (i : U ⟶ X) (j : V ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ f = g ≫ j) (s : V) :
    ∃ q : g.fiber s ⟶ f.fiber (j s), IsOpenImmersion q ∧ q ≫ f.fiberι (j s) = g.fiberι s ≫ i ∧
      q ≫ f.fiberToSpecResidueField (j s) =
        g.fiberToSpecResidueField s ≫ Spec.map (j.residueFieldMap s) :=
  have : IsOpenImmersion (Spec.map (j.residueFieldMap s)) := IsOpenImmersion.of_isIso _
  ⟨pullback.map g _ f _ i (Spec.map (j.residueFieldMap s)) j h.symm
      (j.SpecMap_residueFieldMap_fromSpecResidueField s).symm,
    Scheme.pullback_map_isOpenImmersion _ _ _ _ _ _ _ _ _, pullback.lift_fst _ _ _,
    pullback.lift_snd _ _ _⟩

/-- Let `i ≫ f = g ≫ j` with open immersions `i` and `j`.  Then `f` is regular at `i x` if and only
if `g` is regular at `x`. -/
public theorem isRegularAt_iff_of_comp_eq {X S U V : Scheme.{u}} (f : X ⟶ S) (g : U ⟶ V)
    (i : U ⟶ X) (j : V ⟶ S) [IsOpenImmersion i] [IsOpenImmersion j] (h : i ≫ f = g ≫ j) (x : U) :
    f.IsRegularAt (i x) ↔ g.IsRegularAt x := by
  refine and_congr (isFlatAt_iff_of_comp_eq f g i j h x) ?_
  have key : ∀ (s : S) (_ : f (i x) = s) (z : f.fiber s), f.fiberι s z = i x →
      (IsGeometricallyRegularAt (f.fiberToSpecResidueField (f (i x))) (f.asFiber (i x)) ↔
        IsGeometricallyRegularAt (f.fiberToSpecResidueField s) z) := by
    rintro _ rfl z hz
    obtain rfl : z = f.asFiber (i x) :=
      (f.fiberι (f (i x))).isEmbedding.injective (hz.trans (f.fiberι_asFiber (i x)).symm)
    rfl
  obtain ⟨q, _, hq, hq'⟩ := exists_isOpenImmersion_fiber f g i j h (g x)
  have hz : f.fiberι (j (g x)) (q (g.asFiber x)) = i x := by
    rw [← Scheme.Hom.comp_apply, hq, Scheme.Hom.comp_apply, g.fiberι_asFiber]
  let α : CommRingCat.of (S.residueField (j (g x))) ⟶ CommRingCat.of (V.residueField (g x)) :=
    j.residueFieldMap (g x)
  have : IsIso α := inferInstanceAs (IsIso (j.residueFieldMap (g x)))
  exact (key _ (congrArg (fun k : U ⟶ S ↦ k x) h) _ hz).trans
    (isGeometricallyRegularAt_iff_of_isOpenImmersion _ _ q α hq' (g.asFiber x)).symm

/-- The spectrum of a Noetherian algebra over a field is geometrically regular if and only if the
algebra is. -/
private theorem isGeometricallyRegular_specMap_iff (k A : Type u) [Field k] [CommRing A]
    [Algebra k A] [IsNoetherianRing A] :
    IsGeometricallyRegular (Spec.map (CommRingCat.ofHom (algebraMap k A))) ↔
      Algebra.IsGeometricallyRegular k A := by
  have key (K : Type u) [Field K] [Algebra k K] :
      IsRegular (pullback (Spec.map (CommRingCat.ofHom (algebraMap k A)))
        (Spec.map (CommRingCat.ofHom (algebraMap k K)))) ↔ IsRegularRing (K ⊗[k] A) :=
    (ObjectProperty.prop_iff_of_iso IsRegular (pullbackSpecIso k A K)).trans
      ((isRegular_spec_iff (A ⊗[k] K)).trans
        ⟨fun _ ↦ IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k A K).toRingEquiv,
          fun _ ↦ IsRegularRing.of_ringEquiv (Algebra.TensorProduct.comm k K A).toRingEquiv⟩)
  rw [isGeometricallyRegular_iff_isRegular_baseChange k (Spec (.of A))]
  exact ⟨fun h ↦ ⟨fun K _ _ _ ↦ (key K).mp (h K)⟩, fun _ K _ _ _ ↦ (key K).mpr inferInstance⟩

/-- The morphism `Spec S ⟶ Spec R` is regular with locally Noetherian fibres if and only if `R → S`
is a regular ring homomorphism. -/
private theorem isRegular_specMap_iff {R S : Type u} [CommRing R] [CommRing S] [Algebra R S] :
    ((∀ p, IsLocallyNoetherian ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p)) ∧
        (Spec.map (CommRingCat.ofHom (algebraMap R S))).IsRegular) ↔
      RingHom.IsRegular (algebraMap R S) := by
  let e (p : PrimeSpectrum R) := Spec.fiberToSpecResidueFieldIso R S p
  have hN (p : PrimeSpectrum R) :
      IsLocallyNoetherian ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiber p) ↔
        IsNoetherianRing (p.asIdeal.Fiber S) :=
    (ObjectProperty.prop_iff_of_iso IsLocallyNoetherian ((Arrow.leftFunc).mapIso (e p))).trans
      isLocallyNoetherian_Spec
  have hG (p : PrimeSpectrum R) (_ : IsNoetherianRing (p.asIdeal.Fiber S)) :
      IsGeometricallyRegular
          ((Spec.map (CommRingCat.ofHom (algebraMap R S))).fiberToSpecResidueField p) ↔
        Algebra.IsGeometricallyRegular p.asIdeal.ResidueField (p.asIdeal.Fiber S) :=
    (isGeometricallyRegular_iff_of_arrowIso _ _ (e p)).trans
      (isGeometricallyRegular_specMap_iff p.asIdeal.ResidueField (p.asIdeal.Fiber S))
  rw [Scheme.Hom.isRegular_iff_flat_and_geometricallyRegularFibers,
    RingHom.isRegular_algebraMap_iff,
    Flat.SpecMap_iff]
  constructor
  · refine fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₂, fun p hp ↦ ?_⟩
    have hp' := (hN ⟨p, hp⟩).mp (h₁ _)
    exact ⟨hp', (hG ⟨p, hp⟩ hp').mp (h₃ _)⟩
  · rintro ⟨h₁, h₂⟩
    have h (p : PrimeSpectrum R) := h₂ p.asIdeal
    exact ⟨fun p ↦ (hN p).mpr (h p).1, h₁, fun p ↦ (hG p (h p).1).mpr (h p).2⟩

/-- A morphism of affine schemes is regular with locally Noetherian fibres if and only if the ring
homomorphism on global sections is regular. -/
private theorem isRegular_iff_isRegularRingHom_appTop {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y]
    (f : X ⟶ Y) : ((∀ y, IsLocallyNoetherian (f.fiber y)) ∧ f.IsRegular) ↔
      RingHom.IsRegular f.appTop.hom := by
  let g : Spec Γ(X, ⊤) ⟶ Spec Γ(Y, ⊤) := Spec.map f.appTop
  have hreg (x : X) : g.IsRegularAt (X.isoSpec.hom x) ↔ f.IsRegularAt x :=
    isRegularAt_iff_of_comp_eq g f X.isoSpec.hom Y.isoSpec.hom (Scheme.isoSpec_hom_naturality f) x
  have hN (y : Y) : IsLocallyNoetherian (f.fiber y) ↔
      IsLocallyNoetherian (g.fiber (Y.isoSpec.hom y)) :=
    ObjectProperty.prop_iff_of_iso IsLocallyNoetherian (fiberIsoSpecMapFiberAppTop f y)
  let _ : Algebra Γ(Y, ⊤) Γ(X, ⊤) := f.appTop.hom.toAlgebra
  refine Iff.trans (and_congr ?_ ?_) (isRegular_specMap_iff (R := Γ(Y, ⊤)) (S := Γ(X, ⊤)))
  · exact ⟨fun h p ↦ by obtain ⟨y, rfl⟩ := Y.isoSpec.hom.surjective p; exact (hN y).mp (h y),
      fun h y ↦ (hN y).mpr (h _)⟩
  · exact ⟨fun h p ↦ by obtain ⟨x, rfl⟩ := X.isoSpec.hom.surjective p; exact (hreg x).mpr (h x),
      fun h x ↦ (hreg x).mp (h _)⟩

/-- Being a regular ring homomorphism is invariant under isomorphisms. -/
private theorem isRegularRingHom_of_arrowIso
    {R S R' S' : Type u} [CommRing R] [CommRing S] [CommRing R'] [CommRing S']
    (f : R →+* S) (g : R' →+* S')
    (e : Arrow.mk (CommRingCat.ofHom f) ≅ Arrow.mk (CommRingCat.ofHom g))
    (h : RingHom.IsRegular f) : RingHom.IsRegular g := by
  let eR : R ≃+* R' := (asIso e.hom.left).commRingCatIsoToRingEquiv
  let eS : S ≃+* S' := (asIso e.hom.right).commRingCatIsoToRingEquiv
  let : Algebra R S := f.toAlgebra
  let : Algebra R' S' := g.toAlgebra
  have hAlg : RingHom.IsRegular (algebraMap R S) := by
    simpa [RingHom.algebraMap_toAlgebra] using h
  have hcompat : ∀ r, eS (algebraMap R S r) = algebraMap R' S' (eR r) := fun r ↦
    (congrArg (fun m : CommRingCat.of R ⟶ CommRingCat.of S' ↦ m.hom r) (Arrow.w e.hom)).symm
  have h' := DCAG.RegularRingHom.isRegularRingHom_of_ringEquiv eR eS hcompat hAlg
  simpa [RingHom.algebraMap_toAlgebra] using h'

/-- Let `U` and `V` be affine opens with `f(U) ⊆ V`.  Then `U ⟶ V` is regular with locally
Noetherian fibres if and only if `Γ(Y, V) → Γ(X, U)` is a regular ring homomorphism. -/
private theorem isRegular_resLE_iff {X Y : Scheme.{u}} (f : X ⟶ Y) {U : X.Opens}
    (hU : IsAffineOpen U) {V : Y.Opens} (hV : IsAffineOpen V) (hUV : U ≤ f ⁻¹ᵁ V) :
    ((∀ y, IsLocallyNoetherian ((f.resLE V U hUV).fiber y)) ∧ (f.resLE V U hUV).IsRegular) ↔
      RingHom.IsRegular (f.appLE V U hUV).hom :=
  have : IsAffine U.toScheme := hU
  have : IsAffine V.toScheme := hV
  (isRegular_iff_isRegularRingHom_appTop _).trans
    ⟨isRegularRingHom_of_arrowIso _ _ (arrowResLEAppIso f V U hUV),
      isRegularRingHom_of_arrowIso _ _ (arrowResLEAppIso f V U hUV).symm⟩

/-- The affine opens of `Y` cover `Y`, and the inverse image of each is covered by affine opens. -/
private lemma exists_isAffineOpen_cover {X Y : Scheme.{u}} (f : X ⟶ Y) :
    ∃ (J : Type u) (V : J → Y.Opens), IsOpenCover V ∧ (∀ j, IsAffineOpen (V j)) ∧
      ∀ j, ∃ (I : Type u) (U : I → X.Opens), (⨆ i, U i) = f ⁻¹ᵁ V j ∧ ∀ i, IsAffineOpen (U i) := by
  refine ⟨Y.affineOpens, fun V ↦ V, iSup_affineOpens_eq_top Y, fun V ↦ V.2, fun V ↦
    ⟨{U : X.affineOpens // (U : X.Opens) ≤ f ⁻¹ᵁ V}, fun U ↦ U.1, ?_, fun U ↦ U.1.2⟩⟩
  refine le_antisymm (iSup_le fun U ↦ U.2) fun x hx ↦ ?_
  obtain ⟨U, hU, hxU, hUV⟩ := exists_isAffineOpen_mem_and_subset hx
  exact Opens.mem_iSup.mpr ⟨⟨⟨U, hU⟩, hUV⟩, hxU⟩

/-- The following are equivalent for a morphism `f : X ⟶ Y` with locally Noetherian fibres: `f` is
regular; `f` is flat with geometrically regular fibres; `Γ(Y, V) → Γ(X, U)` is a regular ring
homomorphism for all affine opens `U` and `V` with `f(U) ⊆ V`; there are open coverings of `Y` by `V
j` and of `f ⁻¹ᵁ V j` by `U i` such that the `U i ⟶ V j` are regular; there are such coverings by
affine opens such that the `Γ(Y, V j) → Γ(X, U i)` are regular ring homomorphisms. -/
@[stacks 07R8]
public theorem Scheme.Hom.regular_tfae {X Y : Scheme.{u}} (f : X ⟶ Y)
    (h : ∀ y : Y, IsLocallyNoetherian (f.fiber y)) :
    List.TFAE [
      Scheme.Hom.IsRegular f,
      Flat f ∧ ∀ y : Y,
        IsGeometricallyRegular (f.fiberToSpecResidueField y),
      ∀ (U : X.Opens) (_ : IsAffineOpen U) (V : Y.Opens) (_ : IsAffineOpen V)
        (hUV : U ≤ f ⁻¹ᵁ V),
        RingHom.IsRegular (f.appLE V U hUV).hom,
      ∃ (J : Type u) (V : J → Y.Opens),
        IsOpenCover V ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            ∀ i, Scheme.Hom.IsRegular
              (f.resLE (V j) (U i) ((le_iSup U i).trans hU.le)),
      ∃ (J : Type u) (V : J → Y.Opens),
        IsOpenCover V ∧
          (∀ j, IsAffineOpen (V j)) ∧
          ∀ j, ∃ (I : Type u) (U : I → X.Opens)
            (hU : (⨆ i, U i) = f ⁻¹ᵁ V j),
            (∀ i, IsAffineOpen (U i)) ∧
              ∀ i,
                let hUV : U i ≤ f ⁻¹ᵁ V j := (le_iSup U i).trans hU.le
                RingHom.IsRegular (f.appLE (V j) (U i) hUV).hom] := by
  have hres {U : X.Opens} {V : Y.Opens} (hUV : U ≤ f ⁻¹ᵁ V) (x : U) :
      f.IsRegularAt (U.ι x) ↔ (f.resLE V U hUV).IsRegularAt x :=
    isRegularAt_iff_of_comp_eq f _ U.ι V.ι (Scheme.Hom.resLE_comp_ι f hUV).symm x
  tfae_have 1 ↔ 2 := Scheme.Hom.isRegular_iff_flat_and_geometricallyRegularFibers f
  tfae_have 1 → 3 := fun hf U hU V hV hUV ↦ (isRegular_resLE_iff f hU hV hUV).mp
    ⟨fun y ↦ by
      obtain ⟨q, _, -⟩ := exists_isOpenImmersion_fiber f (f.resLE V U hUV) U.ι V.ι
        (Scheme.Hom.resLE_comp_ι f hUV).symm y
      have := h (V.ι y)
      exact isLocallyNoetherian_of_isOpenImmersion q, fun x ↦ (hres hUV x).mp (hf _)⟩
  tfae_have 3 → 5 := fun h₃ ↦ by
    obtain ⟨J, V, hV, hV', hU⟩ := exists_isAffineOpen_cover f
    refine ⟨J, V, hV, hV', fun j ↦ ?_⟩
    obtain ⟨I, U, hU, hU'⟩ := hU j
    exact ⟨I, U, hU, hU', fun i ↦ h₃ _ (hU' i) _ (hV' j) _⟩
  tfae_have 5 → 4 := fun ⟨J, V, hV, hV', hU⟩ ↦ ⟨J, V, hV, fun j ↦
    have ⟨I, U, hU, hU', hreg⟩ := hU j
    ⟨I, U, hU, fun i ↦ ((isRegular_resLE_iff f (hU' i) (hV' j) _).mpr (hreg i)).2⟩⟩
  tfae_have 4 → 1 := by
    rintro ⟨J, V, hV, hcover⟩ x
    obtain ⟨j, hxV⟩ := hV.exists_mem (f x)
    obtain ⟨I, U, hU, hreg⟩ := hcover j
    obtain ⟨i, hxi⟩ := Opens.mem_iSup.mp (hU ▸ hxV : x ∈ ⨆ i, U i)
    exact (hres ((le_iSup U i).trans hU.le) ⟨x, hxi⟩).mpr (hreg i ⟨x, hxi⟩)
  tfae_finish

end AlgebraicGeometry
