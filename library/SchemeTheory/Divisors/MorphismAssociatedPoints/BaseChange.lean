/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/MorphismAssociatedPoints/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Preliminaries.CommutativeAlgebra.Serre.Defs
public import Preliminaries.SheavesOfModules.Flat.TensorPreservesMono
public import Preliminaries.Topology.Constructible.MeetConstructible
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.MorphismAssociatedPoints.Flat
public import SchemeTheory.Divisors.RelativeAssassin.TensorPullback
public import SchemeTheory.MoreOnFlatness.RelativelyPure.BaseChange
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MorphismsOfSchemes.AssociatedPointsPullback
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
public import SchemeTheory.Varieties.Defs.Fibre
import Preliminaries.Tags.StacksAttribute
import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk

/-!
# The relative assassin under base change

Let `f : X ⟶ S` be locally of finite type, `g : S' ⟶ S` a morphism and `F` a quasi-coherent module
on `X`. A point `x'` of `X ×_S S'` over `x`, `s'` and `s` lies in the relative assassin of the
pullback of `F` if and only if `x` lies in that of `F` and the point of `Spec (κ(x) ⊗ κ(s'))` given
by `x'` is the generic point of an irreducible component. The map between the fibers is flat, and
the tensor product over `κ(s)` is Cohen–Macaulay, so its associated primes are minimal.

## Main results

* `AlgebraicGeometry.mem_relativeAssassin_pullback_iff`

## References

* [Stacks Project, Tag 05DC](https://stacks.math.columbia.edu/tag/05DC)
-/

@[expose] public section

open CategoryTheory Limits RingedSpaceModuleAdjunction TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### Fibers after base change -/

/-- The morphism from the fiber of `X ×_S S' ⟶ S'` over `s'` to the fiber of `f` over `g s'`. -/
private noncomputable def fiberBaseChangeFiberMap {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (s' : S') : (pullback.snd f g).fiber s' ⟶ f.fiber (g s') :=
  pullback.map _ _ _ _ (pullback.fst f g)
    (Spec.map (g.residueFieldMap s')) g (by simp [pullback.condition]) (by simp)

/-- The isomorphism `fiberPullbackIso f g s'` is compatible with `fiberBaseChangeFiberMap f g s'`.
-/
private lemma fiberPullbackIso_hom_fst {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') :
    (fiberPullbackIso f g s').hom ≫
        pullback.fst (f.fiberToSpecResidueField (g s'))
          (Spec.map (g.residueFieldMap s')) = fiberBaseChangeFiberMap f g s' :=
  (isPullback_fiberToSpecResidueField_of_isPullback
    (IsPullback.of_hasPullback f g) s').isoPullback_hom_fst

/-- The morphism between the fibers is compatible with the projection to `X`. -/
private lemma fiberBaseChangeFiberMap_fiberι {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') :
    fiberBaseChangeFiberMap f g s' ≫ f.fiberι (g s') =
      (pullback.snd f g).fiberι s' ≫ pullback.fst f g := by
  unfold fiberBaseChangeFiberMap Scheme.Hom.fiberι
  exact pullback.lift_fst _ _ _

/-- A point of the fiber over `s'` and its image in the fiber over `g s'` have the same image in
`X`. -/
private lemma apply_fiberι_fiberBaseChangeFiberMap {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') (z : (pullback.snd f g).fiber s') :
    f.fiberι (g s') (fiberBaseChangeFiberMap f g s' z) =
      pullback.fst f g ((pullback.snd f g).fiberι s' z) :=
  congrArg (fun k : _ ⟶ X ↦ k z) (fiberBaseChangeFiberMap_fiberι f g s')

/-- The morphism between the fibers is flat. -/
private theorem fiberBaseChangeFiberMap_flat {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') :
    Flat (fiberBaseChangeFiberMap f g s') := by
  let q := Spec.map (g.residueFieldMap s')
  have hq : Flat q := by
    apply Flat.SpecMap_iff.mpr
    let : Algebra (S.residueField (g s')) (S'.residueField s') :=
      (g.residueFieldMap s').hom.toAlgebra
    change Module.Flat (S.residueField (g s')) (S'.residueField s')
    infer_instance
  have hp : Flat (pullback.fst (f.fiberToSpecResidueField (g s')) q) := by
    have : MorphismProperty.IsStableUnderBaseChangeAlong
        (P := @Flat) (f.fiberToSpecResidueField (g s')) :=
      ⟨fun pb h ↦ Flat.isStableUnderBaseChange.of_isPullback pb h⟩
    exact MorphismProperty.pullback_fst (f.fiberToSpecResidueField (g s')) q hq
  rw [← fiberPullbackIso_hom_fst f g s']
  infer_instance

/-- The restriction to the fiber over `s'` of the pullback of `F` is the pullback of the restriction
of `F` to the fiber over `g s'`. -/
private noncomputable def fiberModuleComparisonIso {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') (F : X.Modules) :
    ((Scheme.Modules.pullback ((pullback.snd f g).fiberι s')).obj
        ((Scheme.Modules.pullback (pullback.fst f g)).obj F)) ≅
      ((Scheme.Modules.pullback (fiberBaseChangeFiberMap f g s')).obj
        ((Scheme.Modules.pullback (f.fiberι (g s'))).obj F)) :=
  (Scheme.Modules.pullbackComp ((pullback.snd f g).fiberι s')
      (pullback.fst f g)).app F ≪≫
    eqToIso (by rw [fiberBaseChangeFiberMap_fiberι]) ≪≫
      ((Scheme.Modules.pullbackComp (fiberBaseChangeFiberMap f g s')
        (f.fiberι (g s'))).app F).symm

/-! ### Residue fields at points of a fiber -/

/-- The inclusion of a fiber induces isomorphisms of residue fields. -/
private lemma fiberι_residueFieldMap_isIso {X S : Scheme.{u}} (f : X ⟶ S)
    (s : S) (y : f.fiber s) : IsIso ((f.fiberι s).residueFieldMap y) := by
  let g := S.fromSpecResidueField s
  let T : Scheme.Pullback.Triplet f g := Scheme.Pullback.Triplet.ofPoint y
  let q := Scheme.Pullback.SpecOfPoint y
  have hβ : IsIso ((S.residueFieldCongr T.hy).inv ≫ g.residueFieldMap T.y) := by
    let : IsIso (g.residueFieldMap T.y) :=
      isIso_residueFieldMap_fromSpecResidueField S s T.y
    infer_instance
  have : IsIso T.tensorInl := by
    change IsIso (pushout.inl _ _)
    exact CategoryTheory.Limits.pushout_inl_iso_of_right_iso _ _
  have hT : IsIso (T.SpecTensorTo.residueFieldMap q) := by
    have h := Scheme.Pullback.isIso_residueFieldMap_specTensorTo_comp_residueFieldIso T q
    exact IsIso.of_isIso_comp_right _ (Scheme.Spec.residueFieldIso T.tensor q).hom
  have hcomp : IsIso ((T.SpecTensorTo ≫ pullback.fst f g).residueFieldMap q) := by
    rw [T.specTensorTo_fst, Scheme.residueFieldMap_comp]
    exact IsIso.comp_isIso' (isIso_residueFieldMap_fromSpecResidueField X T.x _) inferInstance
  rw [Scheme.residueFieldMap_comp] at hcomp
  have hIso : IsIso ((pullback.fst f g).residueFieldMap (T.SpecTensorTo q)) := by
    have : IsIso ((pullback.fst f g).residueFieldMap (T.SpecTensorTo q) ≫
        T.SpecTensorTo.residueFieldMap q) := hcomp
    exact IsIso.of_isIso_comp_right
      (g := (pullback.fst f g).residueFieldMap (T.SpecTensorTo q))
      (f := T.SpecTensorTo.residueFieldMap q)
  rw [← Scheme.Pullback.SpecTensorTo_SpecOfPoint y]
  simpa [Scheme.Hom.fiberι, Scheme.Hom.fiber, g, T, q] using hIso

/-! ### Associated primes and associated points -/

/-- The tensor product of the structure sheaf with a module is the module. -/
private noncomputable def tensorSheafUnitIso (X : RingedSpace.{u, u})
    (G : SheafOfModules.{u} (structureSheafRing X)) :
    (((DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩).obj
        ((SheafOfModules.unit (structureSheafRing X)))).obj (G)) ≅ G := by
  -- The monoidal structure is stated for the same presheaf of rings, written as a composite.
  letI : MonoidalCategory (PresheafOfModules.{u} (structureSheafRing X).obj) :=
    inferInstanceAs (MonoidalCategory
      (PresheafOfModules.{u} (X.presheaf ⋙ forget₂ CommRingCat.{u} RingCat.{u})))
  exact (DCAG.SheafOfModules.Tensor.sheafification ⟨X.presheaf, X.IsSheaf⟩).mapIso
      (MonoidalCategoryStruct.leftUnitor G.val) ≪≫
    (asIso (DCAG.SheafOfModules.Tensor.sheafificationAdjunction
      ⟨X.presheaf, X.IsSheaf⟩).counit).app G

/-! ### The fiber over a point of a fiber -/

/-- The points of `X`, `S'` and `S` given by a point of the fiber of `f` over `g s'`. -/
private noncomputable abbrev fiberTriplet {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    (s' : S') (y : f.fiber (g s')) : Scheme.Pullback.Triplet f g :=
  ⟨f.fiberι (g s') y, s', g s', f.apply_fiberι (g s') y, rfl⟩

/-- The morphism from the residue field of a point `y` of a fiber to that of `g s'` factors through
the residue field of the image of `y` in `X`. -/
private lemma fromSpecResidueField_fiberToSpecResidueField {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') (y : f.fiber (g s')) :
    (f.fiber (g s')).fromSpecResidueField y ≫ f.fiberToSpecResidueField (g s') =
      Spec.map ((f.fiberι (g s')).residueFieldMap y) ≫
        Spec.map ((S.residueFieldCongr (fiberTriplet f g s' y).hx).inv ≫
          f.residueFieldMap (fiberTriplet f g s' y).x) := by
  have ha : Spec.map ((S.residueFieldCongr (fiberTriplet f g s' y).hx).inv ≫
        f.residueFieldMap (fiberTriplet f g s' y).x) ≫ S.fromSpecResidueField (g s') =
      X.fromSpecResidueField (f.fiberι (g s') y) ≫ f := by
    simp only [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_inv]
    rw [Scheme.residueFieldCongr_fromSpecResidueField,
      Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]
  apply (cancel_mono (S.fromSpecResidueField (g s'))).mp
  simp only [Category.assoc]
  rw [ha, ← Scheme.Hom.fiber_fac]
  simpa only [Category.assoc] using
    congrArg (fun k : Spec ((f.fiber (g s')).residueField y) ⟶ X ↦ k ≫ f)
      ((f.fiberι (g s')).SpecMap_residueFieldMap_fromSpecResidueField y).symm

/-- The fiber over `y` of the morphism between the fibers is the fiber product of the residue fields
of `y` and `s'`. -/
private lemma isPullback_pointFiber {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (s' : S')
    (y : f.fiber (g s')) :
    IsPullback
      ((fiberBaseChangeFiberMap f g s').fiberToSpecResidueField y ≫
        Spec.map ((f.fiberι (g s')).residueFieldMap y))
      ((fiberBaseChangeFiberMap f g s').fiberι y ≫
        (pullback.snd f g).fiberToSpecResidueField s')
      (Spec.map ((S.residueFieldCongr (fiberTriplet f g s' y).hx).inv ≫
        f.residueFieldMap (fiberTriplet f g s' y).x))
      (Spec.map (g.residueFieldMap s')) := by
  have : IsIso ((f.fiberι (g s')).residueFieldMap y) :=
    fiberι_residueFieldMap_isIso f (g s') y
  have hinner := (IsPullback.of_hasPullback (fiberBaseChangeFiberMap f g s')
      ((f.fiber (g s')).fromSpecResidueField y)).flip.paste_vert
    (isPullback_fiberToSpecResidueField_of_isPullback (IsPullback.of_hasPullback f g) s')
  have hright : IsPullback (Spec.map ((f.fiberι (g s')).residueFieldMap y))
      ((f.fiber (g s')).fromSpecResidueField y ≫ f.fiberToSpecResidueField (g s'))
      (Spec.map ((S.residueFieldCongr (fiberTriplet f g s' y).hx).inv ≫
        f.residueFieldMap (fiberTriplet f g s' y).x))
      (𝟙 (Spec (S.residueField (g s')))) :=
    IsPullback.of_horiz_isIso
      ⟨by simpa using (fromSpecResidueField_fiberToSpecResidueField f g s' y).symm⟩
  have hpaste := hinner.paste_horiz hright
  rwa [Category.comp_id] at hpaste

/-- The spectrum of the tensor product of the residue fields is their fiber product. -/
private lemma isPullback_specMap_tensor_fiberTriplet {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') (y : f.fiber (g s')) :
    IsPullback (Spec.map (fiberTriplet f g s' y).tensorInl)
      (Spec.map (fiberTriplet f g s' y).tensorInr)
      (Spec.map ((S.residueFieldCongr (fiberTriplet f g s' y).hx).inv ≫
        f.residueFieldMap (fiberTriplet f g s' y).x))
      (Spec.map (g.residueFieldMap s')) := by
  have h := (fiberTriplet f g s' y).isPullback_SpecMap_tensor
  rwa [show Spec.map ((S.residueFieldCongr (fiberTriplet f g s' y).hy).inv ≫
      g.residueFieldMap (fiberTriplet f g s' y).y) = Spec.map (g.residueFieldMap s') by
    simp] at h

/-- The fiber over `y` of the morphism between the fibers is the spectrum of the tensor product of
the residue fields. -/
private noncomputable def pointFiberTensorIso {X S S' : Scheme.{u}} (f : X ⟶ S)
    (g : S' ⟶ S) (s' : S') (y : f.fiber (g s')) :
    (fiberBaseChangeFiberMap f g s').fiber y ≅ Spec (fiberTriplet f g s' y).tensor :=
  (isPullback_pointFiber f g s' y).isoIsPullback _ _
    (isPullback_specMap_tensor_fiberTriplet f g s' y)

/-- The isomorphism `pointFiberTensorIso` is compatible with the projections to the residue field of
`y`. -/
private lemma pointFiberTensorIso_hom_inl {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') (y : f.fiber (g s')) :
    (pointFiberTensorIso f g s' y).hom ≫ Spec.map (fiberTriplet f g s' y).tensorInl =
      (fiberBaseChangeFiberMap f g s').fiberToSpecResidueField y ≫
        Spec.map ((f.fiberι (g s')).residueFieldMap y) :=
  (isPullback_pointFiber f g s' y).isoIsPullback_hom_fst _ _
    (isPullback_specMap_tensor_fiberTriplet f g s' y)

/-- The isomorphism `pointFiberTensorIso` is compatible with the projections to the residue field of
`s'`. -/
private lemma pointFiberTensorIso_hom_inr {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') (y : f.fiber (g s')) :
    (pointFiberTensorIso f g s' y).hom ≫ Spec.map (fiberTriplet f g s' y).tensorInr =
      (fiberBaseChangeFiberMap f g s').fiberι y ≫
        (pullback.snd f g).fiberToSpecResidueField s' :=
  (isPullback_pointFiber f g s' y).isoIsPullback_hom_snd _ _
    (isPullback_specMap_tensor_fiberTriplet f g s' y)

/-- The isomorphism `pointFiberTensorIso` is compatible with the morphisms to `X ×_S S'`. -/
private lemma pointFiberTensorIso_hom_SpecTensorTo {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) (s' : S') (y : f.fiber (g s')) :
    (pointFiberTensorIso f g s' y).hom ≫ (fiberTriplet f g s' y).SpecTensorTo =
      (fiberBaseChangeFiberMap f g s').fiberι y ≫ (pullback.snd f g).fiberι s' := by
  apply pullback.hom_ext
  · rw [Category.assoc, Scheme.Pullback.Triplet.specTensorTo_fst,
      ← Category.assoc, pointFiberTensorIso_hom_inl]
    simp only [Category.assoc]
    rw [Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField, ← Category.assoc,
      ← Scheme.Hom.fiber_fac, Category.assoc, fiberBaseChangeFiberMap_fiberι]
  · rw [Category.assoc, Scheme.Pullback.Triplet.specTensorTo_snd,
      ← Category.assoc, pointFiberTensorIso_hom_inr]
    simp only [Category.assoc]
    rw [← Scheme.Hom.fiber_fac]

/-! ### Associated points and generic points -/

/-- A point of a scheme is associated if and only if the maximal ideal of its local ring is an
associated prime. -/
private lemma schemeAssociatedPoints_iff_stalk (X : Scheme.{u}) (x : X) :
    x ∈ DCAG.Divisors.schemeAssociatedPoints X ↔
      IsStrictlyAssociatedPrime (X.presheaf.stalk x) (X.presheaf.stalk x)
        (IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :=
  DCAG.Divisors.isAssociatedPrimeStacks_of_linearEquiv_iff (structureSheafStalkLinearEquiv X x) _

/-- If the maximal ideal of a local ring is an associated prime, then so is that of an isomorphic
ring. -/
private lemma isAssociatedPrimeStacks_maximalIdeal_of_ringEquiv {A B : Type*}
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] (e : A ≃+* B)
    (h : IsStrictlyAssociatedPrime A A (IsLocalRing.maximalIdeal A)) :
    IsStrictlyAssociatedPrime B B (IsLocalRing.maximalIdeal B) := by
  obtain ⟨hp, m, hm⟩ := h
  refine ⟨(IsLocalRing.maximalIdeal.isMaximal B).isPrime, e m, ?_⟩
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  rw [Submodule.mem_colon_span_singleton, Submodule.mem_bot]
  change e a * e m = 0 ↔ _
  rw [← map_mul, map_eq_zero_iff e e.injective]
  have h : a * m = 0 ↔ a ∈ IsLocalRing.maximalIdeal A := by
    rw [← hm, Submodule.mem_colon_span_singleton, Submodule.mem_bot, smul_eq_mul]
  rw [h, IsLocalRing.mem_maximalIdeal, IsLocalRing.mem_maximalIdeal]
  exact not_congr ⟨fun h ↦ h.map e.toMonoidHom,
    fun h ↦ by simpa using h.map e.symm.toMonoidHom⟩

/-- The maximal ideal of a local ring is an associated prime if and only if that of an isomorphic
ring is. -/
private lemma isAssociatedPrimeStacks_maximalIdeal_ringEquiv {R S : Type*}
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] (e : R ≃+* S) :
    IsStrictlyAssociatedPrime R R (IsLocalRing.maximalIdeal R) ↔
      IsStrictlyAssociatedPrime S S (IsLocalRing.maximalIdeal S) :=
  ⟨isAssociatedPrimeStacks_maximalIdeal_of_ringEquiv e,
    isAssociatedPrimeStacks_maximalIdeal_of_ringEquiv e.symm⟩

/-- An isomorphism of schemes preserves associated points. -/
private lemma schemeAssociatedPoints_iso {X Y : Scheme.{u}} (e : X ≅ Y) (x : X) :
    x ∈ DCAG.Divisors.schemeAssociatedPoints X ↔
      e.hom x ∈ DCAG.Divisors.schemeAssociatedPoints Y := by
  rw [schemeAssociatedPoints_iff_stalk, schemeAssociatedPoints_iff_stalk]
  exact (isAssociatedPrimeStacks_maximalIdeal_ringEquiv
    (CategoryTheory.Iso.commRingCatIsoToRingEquiv (asIso (e.hom.stalkMap x)))).symm

/-- The associated points of the spectrum of a Noetherian ring are its associated primes. -/
private lemma schemeAssociatedPoints_spec (R : CommRingCat.{u}) [IsNoetherianRing R]
    (p : Spec R) : p ∈ DCAG.Divisors.schemeAssociatedPoints (Spec R) ↔
      p.asIdeal ∈ associatedPrimes R R := by
  have : p.asIdeal.IsPrime := p.isPrime
  rw [schemeAssociatedPoints_iff_stalk,
    isAssociatedPrimeStacks_maximalIdeal_ringEquiv
      (CategoryTheory.Iso.commRingCatIsoToRingEquiv (Spec.stalkIso R p)),
    isAssociatedPrimeStacks_iff_mem_associatedPrimes]
  rw [←
    Module.associatedPrimes.preimage_comap_associatedPrimes_eq_associatedPrimes_of_isLocalizedModule
      p.asIdeal.primeCompl (Localization.AtPrime p.asIdeal)
      (Algebra.linearMap R (Localization.AtPrime p.asIdeal))]
  change (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).comap
    (algebraMap R (Localization.AtPrime p.asIdeal)) ∈ associatedPrimes R R ↔ _
  have hp : (IsLocalRing.maximalIdeal (Localization.AtPrime p.asIdeal)).comap
      (algebraMap R (Localization.AtPrime p.asIdeal)) = p.asIdeal := by
    ext r
    exact IsLocalization.AtPrime.to_map_mem_maximal_iff
      (Localization.AtPrime p.asIdeal) p.asIdeal r
  rw [hp]

/-- The associated primes of a Noetherian Cohen–Macaulay ring are its minimal primes. -/
private lemma associatedPrimes_eq_minimal_of_cohenMacaulay {R : Type*} [CommRing R]
    [IsNoetherianRing R] (hCM : Module.IsCohenMacaulay R R) (p : PrimeSpectrum R) :
    p.asIdeal ∈ associatedPrimes R R ↔ p.asIdeal ∈ minimalPrimes R := by
  have hmin : ∀ q ∈ associatedPrimes R R, Minimal (· ∈ associatedPrimes R R) q :=
    Module.forall_minimal_mem_associatedPrimes_iff_min_one_supportDim_le_depth.mpr
      (fun q ↦ by rw [hCM q (by simp [Module.support_self])]; exact min_le_right _ _)
  have hp := Set.ext_iff.mp
    (Module.setOf_minimal_support_eq_setOf_minimal_associatedPrimes (R := R) (M := R)) p
  simp only [Set.mem_ofPred_eq, Module.support_self] at hp
  rw [← PrimeSpectrum.isMin_iff]
  exact ⟨fun ha q hqp ↦ (hp.mpr ⟨ha, fun q hq hqp ↦ (hmin _ ha).2 hq hqp⟩).2 (Set.mem_univ _) hqp,
    fun hm ↦ (hp.mp ⟨Set.mem_univ _, fun q _ hqp ↦ hm hqp⟩).1⟩

/-- A prime is the generic point of an irreducible component of the spectrum if and only if it is
minimal. -/
private lemma generic_primeSpectrum_iff_minimal {R : Type u} [CommRing R]
    (p : PrimeSpectrum R) :
    (∃ Z ∈ irreducibleComponents (PrimeSpectrum R), IsGenericPoint p Z) ↔
      p.asIdeal ∈ minimalPrimes R := by
  have h : (∃ Z ∈ irreducibleComponents (PrimeSpectrum R), IsGenericPoint p Z) ↔
      closure {p} ∈ irreducibleComponents (PrimeSpectrum R) :=
    ⟨fun ⟨_, hZ, h⟩ ↦ h.symm ▸ hZ, fun h ↦ ⟨_, h, rfl⟩⟩
  rw [h, PrimeSpectrum.closure_singleton,
    PrimeSpectrum.zeroLocus_ideal_mem_irreducibleComponents, p.isPrime.isRadical.radical]

/-- The spectrum of a nontrivial ring has a generic point of an irreducible component. -/
lemma exists_isGenericPoint_mem_irreducibleComponents (R : Type u) [CommRing R] [Nontrivial R] :
    ∃ p : PrimeSpectrum R, ∃ Z ∈ irreducibleComponents (PrimeSpectrum R), IsGenericPoint p Z := by
  obtain ⟨I, hI⟩ := Ideal.nonempty_minimalPrimes (I := (⊥ : Ideal R)) bot_ne_top
  exact ⟨⟨I, hI.1.1⟩, (generic_primeSpectrum_iff_minimal _).2 hI⟩

/-- The statement of `generic_primeSpectrum_iff_minimal` for the affine scheme. -/
private lemma generic_spec_iff_minimal (R : CommRingCat.{u}) (p : Spec R) :
    (∃ Z ∈ irreducibleComponents (Spec R), IsGenericPoint p Z) ↔
      p.asIdeal ∈ minimalPrimes R :=
  generic_primeSpectrum_iff_minimal (R := R) p

/-- A homeomorphism maps generic points of irreducible components to such points. -/
private lemma generic_image_homeomorph {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (x : A)
    (h : ∃ Z ∈ irreducibleComponents A, IsGenericPoint x Z) :
    ∃ Z ∈ irreducibleComponents B, IsGenericPoint (e x) Z := by
  obtain ⟨Z, hZ, hx⟩ := h
  refine ⟨e '' Z, image_mem_irreducibleComponents_of_isPreirreducible_fiber e
    e.continuous e.isOpenMap (fun b ↦
      (Set.subsingleton_singleton.preimage e.injective).isPreirreducible)
      e.surjective hZ, ?_⟩
  change closure {e x} = e '' Z
  rw [← Set.image_singleton, ← e.image_closure, hx]

/-- A point is the generic point of an irreducible component if and only if its image under a
homeomorphism is. -/
private lemma generic_homeomorph_iff {A B : Type*} [TopologicalSpace A]
    [TopologicalSpace B] (e : A ≃ₜ B) (x : A) :
    (∃ Z ∈ irreducibleComponents A, IsGenericPoint x Z) ↔
      ∃ Z ∈ irreducibleComponents B, IsGenericPoint (e x) Z := by
  refine ⟨generic_image_homeomorph e x, fun h ↦ ?_⟩
  simpa using generic_image_homeomorph e.symm (e x) h

/-- Let `f` be locally of finite type. A point of the spectrum of the tensor product of residue
fields is associated if and only if it is the generic point of an irreducible component. -/
private lemma tensor_spec_associated_iff_generic {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) [LocallyOfFiniteType f]
    (T : Scheme.Pullback.Triplet f g) (p : Spec T.tensor) :
    p ∈ DCAG.Divisors.schemeAssociatedPoints (Spec T.tensor) ↔
      ∃ Z ∈ irreducibleComponents (Spec T.tensor), IsGenericPoint p Z := by
  obtain ⟨x, y, s, rfl, hy⟩ := T
  let : Algebra (S.residueField (f x)) (X.residueField x) :=
    (f.residueFieldMap x).hom.toAlgebra
  let : Algebra (S.residueField (f x)) (S'.residueField y) :=
    ((S.residueFieldCongr hy).inv ≫ g.residueFieldMap y).hom.toAlgebra
  have hCM := Algebra.TensorProduct.isNoetherianRing_and_isCohenMacaulay_of_essFiniteType
    (S.residueField (f x)) (X.residueField x) (S'.residueField y)
    (Or.inl (residueField_essFiniteType_of_locallyOfFiniteType f x))
  let R := CommRingCat.of (TensorProduct (S.residueField (f x))
    (X.residueField x) (S'.residueField y))
  have : IsNoetherianRing R := hCM.1
  let eR : R ≅ (Scheme.Pullback.Triplet.mk x y (f x) rfl hy).tensor := by
    simpa only [Scheme.Pullback.Triplet.tensor, Scheme.residueFieldCongr_refl,
      Iso.refl_inv, Category.id_comp, RingHom.algebraMap_toAlgebra,
      CommRingCat.ofHom_hom] using
      (CommRingCat.isPushout_tensorProduct (S.residueField (f x))
        (X.residueField x) (S'.residueField y)).isoPushout
  let e := Scheme.Spec.mapIso eR.op
  exact (schemeAssociatedPoints_iso e p).trans
    (((schemeAssociatedPoints_spec R (e.hom p)).trans
      ((associatedPrimes_eq_minimal_of_cohenMacaulay hCM.2 (e.hom p)).trans
        (generic_spec_iff_minimal R (e.hom p)).symm)).trans
          (generic_homeomorph_iff (Scheme.homeoOfIso e) p).symm)

/-! ### The main result -/

/-- The morphism from the spectrum of the tensor product of residue fields to `X ×_S S'` is
injective. -/
private lemma specTensorTo_injective {X S S' : Scheme.{u}}
    {f : X ⟶ S} {g : S' ⟶ S} (T : Scheme.Pullback.Triplet f g) :
    Function.Injective T.SpecTensorTo := by
  intro a b h
  have h' : (⟨T, a⟩ : Σ T : Scheme.Pullback.Triplet f g, Spec T.tensor) = ⟨T, b⟩ :=
    (Scheme.Pullback.carrierEquiv (f := f) (g := g)).symm.injective h
  simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using h'

/-- A point of the fiber over `y` is associated if and only if the point of the spectrum of the
tensor product of residue fields given by its image in `X ×_S S'` is the generic point of an
irreducible component. -/
private lemma associated_pointFiber_iff_generic {X S S' : Scheme.{u}}
    (f : X ⟶ S) (g : S' ⟶ S) [LocallyOfFiniteType f]
    (s' : S') (y : f.fiber (g s')) (w : (fiberBaseChangeFiberMap f g s').fiber y)
    (x' : pullback (C := Scheme.{u}) f g)
    (hw : (pullback.snd f g).fiberι s' ((fiberBaseChangeFiberMap f g s').fiberι y w) = x') :
    w ∈ DCAG.Divisors.associatedPoints
        ((Scheme.Modules.pullback ((fiberBaseChangeFiberMap f g s').fiberι y)).obj
          (structureSheafModule ((pullback.snd f g).fiber s'))) ↔
      ∃ Z ∈ irreducibleComponents (Spec (Scheme.Pullback.Triplet.ofPoint x').tensor),
        IsGenericPoint (Scheme.Pullback.SpecOfPoint x') Z := by
  let T := fiberTriplet f g s' y
  have hT : T = Scheme.Pullback.Triplet.ofPoint x' := by
    apply Scheme.Pullback.Triplet.ext
    · change f.fiberι (g s') y = pullback.fst f g x'
      rw [← hw, ← apply_fiberι_fiberBaseChangeFiberMap, Scheme.Hom.apply_fiberι]
    · change s' = pullback.snd f g x'
      rw [← hw, Scheme.Hom.apply_fiberι]
  let eT : Spec T.tensor ≅ Spec (Scheme.Pullback.Triplet.ofPoint x').tensor :=
    Scheme.Spec.mapIso (Scheme.Pullback.Triplet.tensorCongr hT).symm.op
  let e := pointFiberTensorIso f g s' y ≪≫ eT
  have he : e.hom w = Scheme.Pullback.SpecOfPoint x' := by
    apply specTensorTo_injective (Scheme.Pullback.Triplet.ofPoint x')
    rw [Scheme.Pullback.SpecTensorTo_SpecOfPoint]
    have hcomp : e.hom ≫ (Scheme.Pullback.Triplet.ofPoint x').SpecTensorTo =
        (fiberBaseChangeFiberMap f g s').fiberι y ≫ (pullback.snd f g).fiberι s' := by
      dsimp only [e, eT, Iso.trans_hom, Functor.mapIso_hom, Iso.op_hom, Iso.symm_inv]
      change (pointFiberTensorIso f g s' y).hom ≫
        Spec.map (Scheme.Pullback.Triplet.tensorCongr hT).inv ≫
          (Scheme.Pullback.Triplet.ofPoint x').SpecTensorTo = _
      rw [Scheme.Pullback.Triplet.tensorCongr_inv,
        Scheme.Pullback.tensorCongr_SpecTensorTo, pointFiberTensorIso_hom_SpecTensorTo]
    exact (congrArg (fun k : _ ⟶ pullback (C := Scheme.{u}) f g ↦ k w) hcomp).trans hw
  have hunit := DCAG.Divisors.associatedPoints_congr
    (AlgebraicGeometry.Scheme.Modules.pullbackUnitIso ((fiberBaseChangeFiberMap f g s').fiberι y))
  simp only [Scheme.unitModule] at hunit
  rw [hunit]
  exact (schemeAssociatedPoints_iso e w).trans
    ((tensor_spec_associated_iff_generic f g _ (e.hom w)).trans (by rw [he]))

/-- The associated points of the restriction to the fiber over `s'` of the pullback of `F`, in terms
of the associated points of the restriction of `F` to the fiber over `g s'`. -/
private lemma associatedPoints_pullback_fiberι_eq {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S)
    [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] (s' : S') :
    DCAG.Divisors.associatedPoints ((Scheme.Modules.pullback ((pullback.snd f g).fiberι s')).obj
        ((Scheme.Modules.pullback (pullback.fst f g)).obj F)) =
      ⋃ y ∈ DCAG.Divisors.associatedPoints ((Scheme.Modules.pullback (f.fiberι (g s'))).obj F),
        ((fiberBaseChangeFiberMap f g s').fiberι y) '' DCAG.Divisors.associatedPoints
          ((Scheme.Modules.pullback ((fiberBaseChangeFiberMap f g s').fiberι y)).obj
            (structureSheafModule ((pullback.snd f g).fiber s'))) := by
  let G := (Scheme.Modules.pullback (f.fiberι (g s'))).obj F
  have : IsLocallyNoetherian (f.fiber (g s')) :=
    isLocallyNoetherian_fiber_of_locallyOfFiniteType f (g s')
  have hF : F.IsQuasicoherent := inferInstance
  have : G.IsQuasicoherent := @SheafOfModules.modulePullback_isQuasicoherent _ _
    (f.fiberι (g s')).toLRSHom.toShHom F hF
  have : (structureSheafModule ((pullback.snd f g).fiber s')).IsQuasicoherent :=
    DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit _
  have : Flat (fiberBaseChangeFiberMap f g s') := fiberBaseChangeFiberMap_flat f g s'
  exact (DCAG.Divisors.associatedPoints_congr (fiberModuleComparisonIso f g s' F)).trans
    ((DCAG.Divisors.associatedPoints_congr (tensorSheafUnitIso
      ((pullback.snd f g).fiber s').toLocallyRingedSpace.toRingedSpace
        ((Scheme.Modules.pullback (fiberBaseChangeFiberMap f g s')).obj G))).symm.trans
      (associatedPoints_tensor_pullback_eq_relativeAssassin (fiberBaseChangeFiberMap f g s')
        (structureSheafModule ((pullback.snd f g).fiber s')) G
        (isFlatOver_structureSheafModule _)))

/-- A point `z'` of the fiber over `s'` is associated to the restriction of the pullback of `F` if
and only if its image in `X` lies in the relative assassin of `F` and the point of the spectrum of
the tensor product of residue fields given by `z'` is the generic point of an irreducible component.
-/
private lemma mem_associatedPoints_pullback_fiberι_iff {X S S' : Scheme.{u}} (f : X ⟶ S)
    (g : S' ⟶ S) [LocallyOfFiniteType f] (F : X.Modules) [F.IsQuasicoherent] (s' : S')
    (z' : (pullback.snd f g).fiber s') :
    z' ∈ DCAG.Divisors.associatedPoints
        ((Scheme.Modules.pullback ((pullback.snd f g).fiberι s')).obj
          ((Scheme.Modules.pullback (pullback.fst f g)).obj F)) ↔
      pullback.fst f g ((pullback.snd f g).fiberι s' z') ∈ DCAG.Divisors.relativeAssassin f F ∧
        ∃ Z ∈ irreducibleComponents
            (Spec (Scheme.Pullback.Triplet.ofPoint ((pullback.snd f g).fiberι s' z')).tensor),
          IsGenericPoint (Scheme.Pullback.SpecOfPoint ((pullback.snd f g).fiberι s' z')) Z := by
  let p := fiberBaseChangeFiberMap f g s'
  have hy₀ := apply_fiberι_fiberBaseChangeFiberMap f g s' z'
  let w₀ : p.fiber (p z') := (p.fiberHomeo (p z')).symm ⟨z', rfl⟩
  have hw₀ : p.fiberι (p z') w₀ = z' := Scheme.Hom.fiberι_fiberHomeo_symm p (p z') ⟨z', rfl⟩
  rw [associatedPoints_pullback_fiberι_eq, ← hy₀]
  simp only [Set.mem_iUnion, Set.mem_image]
  constructor
  · rintro ⟨y, hy, w, hw, hzw⟩
    have hyy₀ : y = p z' := (p.apply_fiberι y w).symm.trans (congrArg p hzw)
    subst y
    exact ⟨(DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin f F (g s') _).mp hy,
      (associated_pointFiber_iff_generic f g s' _ w _ (by rw [hzw])).mp hw⟩
  · rintro ⟨hrel, hgeneric⟩
    exact ⟨p z',
      (DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin f F (g s') _).mpr hrel, w₀,
      (associated_pointFiber_iff_generic f g s' _ w₀ _ (by rw [hw₀])).mpr hgeneric, hw₀⟩

/-- Let `f` be locally of finite type and `F` quasi-coherent. A point `x'` of `X ×_S S'` lies in the
relative assassin of the pullback of `F` if and only if its image in `X` lies in that of `F` and the
point of the spectrum of the tensor product of residue fields given by `x'` is the generic point of
an irreducible component. -/
@[stacks 05DC]
theorem mem_relativeAssassin_pullback_iff
    {X S S' : Scheme.{u}} (f : X ⟶ S) (g : S' ⟶ S) (F : X.Modules)
    [F.IsQuasicoherent] [LocallyOfFiniteType f]
    (x' : pullback (C := Scheme.{u}) f g) :
    x' ∈ DCAG.Divisors.relativeAssassin (pullback.snd (C := Scheme.{u}) f g)
        ((Scheme.Modules.pullback (pullback.fst (C := Scheme.{u}) f g)).obj F) ↔
      (pullback.fst (C := Scheme.{u}) f g x' ∈ DCAG.Divisors.relativeAssassin f F ∧
        ∃ Z ∈ irreducibleComponents
            (Spec (Scheme.Pullback.Triplet.ofPoint x').tensor),
          IsGenericPoint (Scheme.Pullback.SpecOfPoint x') Z) := by
  obtain ⟨s', z', rfl⟩ : ∃ s', ∃ z' : (pullback.snd f g).fiber s',
      (pullback.snd f g).fiberι s' z' = x' :=
    ⟨_, _, Scheme.Hom.fiberι_asFiber (pullback.snd f g) x'⟩
  exact (DCAG.Divisors.mem_associatedPoints_fiber_iff_mem_relativeAssassin
    (pullback.snd f g) _ s' z').symm.trans (mem_associatedPoints_pullback_fiberι_iff f g F s' z')

end AlgebraicGeometry
