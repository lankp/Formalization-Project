/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/Basic.lean
StacksFrontier/Homology/Perfect/Filtration.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

import Preliminaries.DerivedCategories.BoundedInduction
public import Preliminaries.DerivedCategories.OperationsOnFullSubcategories
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Preliminaries.DerivedCategories.HomotopyCategory.DegreewiseSplit
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Preliminaries.MoreOnAlgebra.Perfect.Defs
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Characterization
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FlatRepresentative
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The perfect objects of the derived category of a ring

The perfect objects form a triangulated subcategory of `D(R)`. It contains every bounded object
with perfect cohomology modules. An object is perfect if and only if it is pseudo-coherent of finite
Tor dimension.

## Main definitions

* `DCAG.Perfect.finiteProjective`: the finite projective modules.
* `DCAG.Perfect.HasFlatRepresentative`: an object is represented by a complex of flat modules in the
  degrees `[a, b]`.

## Main results

* `DCAG.Perfect.isPerfect_of_distinguished`: two out of three in a distinguished triangle.
* `DCAG.Perfect.isPerfect_of_bounded_of_cohomology_isPerfect`: perfect cohomology modules.
* `DCAG.Perfect.exists_finiteProjective_of_flat_cokernel`: a pseudo-coherent object is perfect if
  one cokernel is flat.
* `DCAG.Perfect.isPerfect_iff_pseudoCoherent_and_finiteTorDimension`: perfect objects are the
  pseudo-coherent ones of finite Tor dimension.

## Implementation notes

`HasFlatRepresentative` is Tor amplitude in `[a, b]` ([stacks 0654]), for modules in a universe that
may be larger than that of the ring.

## References

* [Stacks Project, Tag 0658](https://stacks.math.columbia.edu/tag/0658)
* [Stacks Project, Tag 066R](https://stacks.math.columbia.edu/tag/066R)
* [Stacks Project, Tag 066U](https://stacks.math.columbia.edu/tag/066U)
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated ZeroObject

universe w u v

namespace DCAG.Perfect

/-! ### Finite projective modules -/

section FiniteProjective

variable {R : Type u} [Ring R]

/-- The finite projective modules. -/
def finiteProjective (R : Type u) [Ring R] : ObjectProperty (ModuleCat.{v} R) :=
  fun M ↦ Module.Finite R M ∧ Module.Projective R M

instance : (finiteProjective.{u, v} R).IsClosedUnderIsomorphisms where
  of_iso e h :=
    have := h.1
    have := h.2
    ⟨.equiv e.toLinearEquiv, .of_equiv e.toLinearEquiv⟩

/-- A zero module is finite projective. -/
lemma finiteProjective_of_isZero {M : ModuleCat.{v} R} (hM : IsZero M) : finiteProjective R M :=
  have := ModuleCat.subsingleton_of_isZero hM
  ⟨inferInstance, inferInstance⟩

/-- The direct sum of two finite projective modules is finite projective. -/
lemma finiteProjective_biprod {M N : ModuleCat.{v} R} (hM : finiteProjective R M)
    (hN : finiteProjective R N) : finiteProjective R (M ⊞ N) :=
  have := hM.1
  have := hM.2
  have := hN.1
  have := hN.2
  (finiteProjective R).prop_of_iso (ModuleCat.biprodIsoProd M N).symm
    ⟨inferInstanceAs (Module.Finite R (M × N)), inferInstanceAs (Module.Projective R (M × N))⟩

/-- The terms of the truncation `τ_{≥ a} P` are finite projective if those of `P` and the opcycles
of `P` in degree `a` are. -/
lemma finiteProjective_truncGE_X (P : CochainComplex (ModuleCat.{v} R) ℤ) (a : ℤ)
    (hP : ∀ i, finiteProjective R (P.X i)) (ha : finiteProjective R (P.opcycles a)) (i : ℤ) :
    finiteProjective R ((P.truncGE a).X i) := by
  rcases lt_trichotomy i a with hi | rfl | hi
  · exact finiteProjective_of_isZero ((P.truncGE a).isZero_of_isStrictlyGE a i hi)
  · exact (finiteProjective R).prop_of_iso (P.truncGEXIsoOpcycles i).symm ha
  · exact (finiteProjective R).prop_of_iso (P.truncGEXIso a i hi).symm (hP i)

/-- The differential into degree `j` is exact with the projection onto the opcycles in degree `j`.
-/
lemma exact_d_pOpcycles (P : CochainComplex (ModuleCat.{v} R) ℤ) (i j : ℤ) (hij : i + 1 = j) :
    Function.Exact (P.d i j).hom (P.pOpcycles j).hom :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (ShortComplex.exact_of_g_is_cokernel (.mk _ _ (P.d_pOpcycles i j))
      (P.opcyclesIsCokernel i j (by simp [← hij])))

end FiniteProjective

/-! ### The triangulated subcategory of perfect objects -/

section Triangulated

variable {R : Type u} [Ring R] [HasDerivedCategory.{w} (ModuleCat.{v} R)]

/-- A bounded complex of finite projective modules is perfect. -/
private lemma isPerfect_Q_obj (P : CochainComplex (ModuleCat.{v} R) ℤ) (a b : ℤ)
    [P.IsStrictlyGE a] [P.IsStrictlyLE b] (hP : ∀ i, finiteProjective R (P.X i)) :
    IsPerfect (DerivedCategory.Q.obj P) :=
  ⟨P, a, b, inferInstance, inferInstance, fun i ↦ (hP i).1, fun i ↦ (hP i).2, ⟨Iso.refl _⟩⟩

instance : ObjectProperty.IsClosedUnderIsomorphisms (IsPerfect (R := R)) where
  of_iso := by
    rintro X Y e ⟨P, a, b, ha, hb, hf, hp, ⟨e'⟩⟩
    exact ⟨P, a, b, ha, hb, hf, hp, ⟨e.symm ≪≫ e'⟩⟩

/-- An object isomorphic to a perfect one is perfect. -/
theorem isPerfect_of_iso {K L : DerivedCategory (ModuleCat.{v} R)} (e : K ≅ L) (hL : IsPerfect L) :
    IsPerfect K :=
  ObjectProperty.prop_of_iso _ e.symm hL

/-- A zero object is perfect. -/
theorem isPerfect_of_isZero (K : DerivedCategory (ModuleCat.{v} R)) (hK : IsZero K) :
    IsPerfect K :=
  have h : IsZero (0 : CochainComplex (ModuleCat.{v} R) ℤ) := isZero_zero _
  isPerfect_of_iso (hK.iso (DerivedCategory.Q.map_isZero h)) (isPerfect_Q_obj 0 0 0 fun i ↦
    finiteProjective_of_isZero ((HomologicalComplex.eval _ _ i).map_isZero h))

/-- A shift of a perfect object is perfect. -/
private lemma isPerfect_shift (X : DerivedCategory (ModuleCat.{v} R)) (n : ℤ) (h : IsPerfect X) :
    IsPerfect (X⟦n⟧) := by
  obtain ⟨P, a, b, _, _, hf, hp, ⟨e⟩⟩ := h
  have := P.isStrictlyGE_shift a n (a - n) (by lia)
  have := P.isStrictlyLE_shift b n (b - n) (by lia)
  exact ObjectProperty.prop_of_iso _
    ((DerivedCategory.Q.commShiftIso n).app P ≪≫ (shiftFunctor _ n).mapIso e.symm)
    (isPerfect_Q_obj (P⟦n⟧) (a - n) (b - n) fun i ↦ ⟨hf (i + n), hp (i + n)⟩)

/-- The third object of a distinguished triangle is perfect if the first two are: it is the cone of
a morphism between bounded complexes of finite projective modules. -/
private lemma isPerfect_obj₃ (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distTriang _) (h₁ : IsPerfect T.obj₁) (h₂ : IsPerfect T.obj₂) :
    IsPerfect T.obj₃ := by
  obtain ⟨P, a, b, _, _, hf, hp, ⟨e⟩⟩ := h₁
  obtain ⟨P', a', b', _, _, hf', hp', ⟨e'⟩⟩ := h₂
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  obtain ⟨f, hf₀⟩ := CochainComplex.IsKProjective.Q_map_surjective P P' (e.inv ≫ T.mor₁ ≫ e'.hom)
  have := CochainComplex.isStrictlyGE_mappingCone f a a' (min (a - 1) a')
  have := CochainComplex.isStrictlyLE_mappingCone f b b' (max (b - 1) b')
  refine ObjectProperty.prop_of_iso _ (Triangle.π₃.mapIso (isoTriangleOfIso₁₂ T
      (DerivedCategory.Q.mapTriangle.obj (CochainComplex.mappingCone.triangle f)) hT
      (DerivedCategory.mappingCone_triangle_distinguished f) e e' ?_)).symm
    (isPerfect_Q_obj (CochainComplex.mappingCone f) (min (a - 1) a') (max (b - 1) b') fun i ↦
      (finiteProjective R).prop_of_iso
        (HomologicalComplex.homotopyCofiber.XIsoBiprod f i (i + 1) (by simp)).symm
        (finiteProjective_biprod ⟨hf _, hp _⟩ ⟨hf' _, hp' _⟩))
  exact (by simpa using (e.hom ≫= hf₀).symm : T.mor₁ ≫ e'.hom = e.hom ≫ DerivedCategory.Q.map f)

/-- If two of the three objects of a distinguished triangle in `D(R)` are perfect, so is the third.
-/
@[stacks 066R]
theorem isPerfect_of_distinguished (T : Triangle (DerivedCategory (ModuleCat.{v} R)))
    (hT : T ∈ distTriang _) :
    (IsPerfect T.obj₁ → IsPerfect T.obj₂ → IsPerfect T.obj₃) ∧
    (IsPerfect T.obj₁ → IsPerfect T.obj₃ → IsPerfect T.obj₂) ∧
    (IsPerfect T.obj₂ → IsPerfect T.obj₃ → IsPerfect T.obj₁) :=
  ⟨isPerfect_obj₃ T hT, fun h₁ h₃ ↦ isPerfect_obj₃ T.invRotate (inv_rot_of_distTriang T hT)
      (isPerfect_shift T.obj₃ (-1) h₃) h₁,
    fun h₂ h₃ ↦ ObjectProperty.prop_of_iso _ (shiftShiftNeg T.obj₁ 1) (isPerfect_shift _ (-1)
      (isPerfect_obj₃ T.rotate (rot_of_distTriang T hT) h₂ h₃))⟩

/-- The perfect objects form a triangulated subcategory of `D(R)`. -/
instance : ObjectProperty.IsTriangulated (IsPerfect (R := R)) where
  exists_zero := ⟨DerivedCategory.Q.obj 0, DerivedCategory.Q.map_isZero (isZero_zero _),
    isPerfect_Q_obj 0 0 0 fun i ↦ finiteProjective_of_isZero
      ((HomologicalComplex.eval _ _ i).map_isZero (isZero_zero _))⟩
  isStableUnderShiftBy n := ⟨fun X hX ↦ isPerfect_shift X n hX⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ ↦ (isPerfect_of_distinguished T hT).2.1 h₁ h₃

/-- A bounded object of `D(R)` with perfect cohomology modules is perfect. -/
@[stacks 066U, sga "6 I 4.15" "special case"]
theorem isPerfect_of_bounded_of_cohomology_isPerfect (K : DerivedCategory (ModuleCat.{v} R))
    (hK : (∃ a : ℤ, K.IsGE a) ∧ ∃ b : ℤ, K.IsLE b)
    (hH : ∀ i : ℤ, IsPerfectModule (R := R)
      ((DerivedCategory.homologyFunctor (ModuleCat.{v} R) i).obj K)) :
    IsPerfect K := by
  obtain ⟨⟨a, _⟩, ⟨b, _⟩⟩ := hK
  exact DerivedCategory.prop_of_prop_homology _ a (b - a + 1).toNat K inferInstance
    (DerivedCategory.TStructure.t.isLE_of_le K b _ (by lia)) fun i ↦
      ObjectProperty.prop_of_iso _ (((DerivedCategory.singleFunctors _).shiftIso (-i) i 0
        (by simp)).app _) (isPerfect_shift _ (-i) (hH i))

end Triangulated

/-! ### Perfect is pseudo-coherent of finite Tor dimension -/

section TorDimension

attribute [local instance] HasDerivedCategory.standard

/-- A perfect object is pseudo-coherent. -/
theorem isPseudoCoherent_of_isPerfect {R : Type u} [Ring R]
    (K : DerivedCategory (ModuleCat.{max u v} R)) (hK : IsPerfect K) :
    PseudoCoherence.IsPseudoCoherent K := by
  obtain ⟨P, _, b, _, hb, hf, hp, ⟨e⟩⟩ := hK
  exact (PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective
    K 0).2.1.2 ⟨P, ⟨b, hb⟩, fun n ↦ ⟨hf n, hp n⟩, ⟨e.symm⟩⟩

variable {R : Type u} [CommRing R]

/-- An object `K` of `D(R)` has a *flat representative in `[a, b]`* if it is represented by a
complex of flat modules in these degrees; equivalently, `K` has Tor amplitude in `[a, b]`. -/
def HasFlatRepresentative (K : DerivedCategory (ModuleCat.{max u v} R)) (a b : ℤ) : Prop :=
  ∃ E : CochainComplex (ModuleCat.{max u v} R) ℤ,
    (∀ i : ℤ, Module.Flat R (E.X i)) ∧ E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧
      Nonempty (K ≅ DerivedCategory.Q.obj E)

/-- If a bounded above complex `P` of flat modules has a flat representative in `[a, b]`, then the
cokernel of `Pᵃ⁻¹ ⟶ Pᵃ` is flat. -/
theorem cokernel_flat_of_hasFlatRepresentative (P : CochainComplex (ModuleCat.{max u v} R) ℤ)
    (a b : ℤ) (hbounded : TorAmplitude.BoundedAbove P)
    (hflat : TorAmplitude.IsComplexOfFlats P)
    (hamp : HasFlatRepresentative (DerivedCategory.Q.obj P) a b) :
    Module.Flat R (cokernel (P.d (a - 1) a) : ModuleCat.{max u v} R) := by
  obtain ⟨E, hE, ha, hb, ⟨e⟩⟩ := hamp
  have : Small.{max u v} R := small_max R
  exact TorAmplitude.cokernel_flat_of_flat_representative P E a b hbounded hflat hE ha hb e

/-- An object with a flat representative in `[a, b]` has no cohomology outside `[a, b]`. -/
lemma homology_isZero_of_hasFlatRepresentative (K : DerivedCategory (ModuleCat.{max u v} R))
    (a b i : ℤ) (hK : HasFlatRepresentative K a b) (hi : i < a ∨ b < i) :
    IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K) := by
  obtain ⟨E, -, _, _, ⟨e⟩⟩ := hK
  refine IsZero.of_iso ?_ ((DerivedCategory.homologyFunctor _ i).mapIso e)
  exact hi.elim (DerivedCategory.isZero_of_isGE _ a i ·) (DerivedCategory.isZero_of_isLE _ b i ·)

/-- If `P` is zero above `b`, so is its truncation `τ_{≥ a} P`. -/
lemma truncGE_isStrictlyLE (P : CochainComplex (ModuleCat.{max u v} R) ℤ) (a b : ℤ)
    (hP : P.IsStrictlyLE b) : (P.truncGE a).IsStrictlyLE b :=
  inferInstance

/-- The opcycles of `P` in degree `a` are finite projective if `Pᵃ⁻¹` is finite, `Pᵃ` is finite
projective, and the cokernel of `Pᵃ⁻¹ ⟶ Pᵃ` is flat. -/
private lemma finiteProjective_opcycles_of_flat (P : CochainComplex (ModuleCat.{v} R) ℤ) (a : ℤ)
    [Module.Finite R (P.X (a - 1))] (hP : finiteProjective R (P.X a))
    (hflat : Module.Flat R (cokernel (P.d (a - 1) a) : ModuleCat.{v} R)) :
    finiteProjective R (P.opcycles a) := by
  let e : P.opcycles a ≅ cokernel (P.d (a - 1) a) :=
    IsColimit.coconePointUniqueUpToIso (P.opcyclesIsCokernel (a - 1) a (by simp))
      (colimit.isColimit _)
  have := hP.1
  have := hP.2
  have : Module.Flat R (P.opcycles a) := .of_linearEquiv e.toLinearEquiv
  have : Module.FinitePresentation R (P.X a) := Module.finitePresentation_of_projective R _
  have hπ := (ModuleCat.epi_iff_surjective (P.pOpcycles a)).1 inferInstance
  have : Module.FinitePresentation R (P.opcycles a) :=
    Module.finitePresentation_of_surjective _ hπ (by
      rw [(exact_d_pOpcycles P (a - 1) a (by simp)).linearMap_ker_eq]
      exact Submodule.fg_range _)
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

/-- Let `K` be a pseudo-coherent object without cohomology outside `[a, b]`. If the cokernel of
`Fᵃ⁻¹ ⟶ Fᵃ` is flat for every complex `F` of finite free modules in degrees `≤ b` that represents
`K`, then `K` is represented by a complex of finite projective modules in the degrees `[a, b]`. -/
theorem exists_finiteProjective_of_flat_cokernel
    (K : DerivedCategory (ModuleCat.{max u v} R)) (a b : ℤ)
    (hK : PseudoCoherence.IsPseudoCoherent K)
    (hvan : ∀ i : ℤ, i < a ∨ b < i →
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{max u v} R) i).obj K))
    (hcok : ∀ F : CochainComplex (ModuleCat.{max u v} R) ℤ, F.IsStrictlyLE b →
      (∀ i : ℤ, Module.Free R (F.X i)) → (DerivedCategory.Q.obj F ≅ K) →
        Module.Flat R (cokernel (F.d (a - 1) a) : ModuleCat.{max u v} R)) :
    ∃ E : CochainComplex (ModuleCat.{max u v} R) ℤ,
      (∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Projective R (E.X i)) ∧
        E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧ Nonempty (K ≅ DerivedCategory.Q.obj E) := by
  obtain ⟨F, α, hF, hb, _⟩ :=
    (PseudoCoherence.pseudoCoherent_iff_pseudoCoherentFrom_all_iff_finiteProjective K b).2.2 hK
      fun i hi ↦ hvan i (.inr hi)
  have hFp (i : ℤ) : finiteProjective R (F.X i) :=
    have := (hF i).2
    ⟨(hF i).1, inferInstance⟩
  have hKa : K.IsGE a := (K.isGE_iff a).2 fun i hi ↦ hvan i (.inl hi)
  have : F.IsGE a := (DerivedCategory.isGE_Q_obj_iff F a).1
    (DerivedCategory.TStructure.t.isGE_of_iso (asIso α).symm a)
  have := (hF (a - 1)).1
  exact ⟨F.truncGE a, finiteProjective_truncGE_X F a hFp (finiteProjective_opcycles_of_flat F a
    (hFp a) (hcok F hb (fun i ↦ (hF i).2) (asIso α))), inferInstance, inferInstance,
    ⟨(asIso α).symm ≪≫ asIso (DerivedCategory.Q.map (F.πTruncGE a))⟩⟩

/-- A pseudo-coherent object with a flat representative in `[a, b]` is represented by a complex of
finite projective modules in these degrees. -/
private theorem exists_finiteProjective_representative
    (K : DerivedCategory (ModuleCat.{max u v} R)) (a b : ℤ)
    (hK : PseudoCoherence.IsPseudoCoherent K) (hamp : HasFlatRepresentative K a b) :
    ∃ E : CochainComplex (ModuleCat.{max u v} R) ℤ,
      (∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Projective R (E.X i)) ∧
        E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧ Nonempty (K ≅ DerivedCategory.Q.obj E) := by
  refine exists_finiteProjective_of_flat_cokernel K a b hK
    (fun i ↦ homology_isZero_of_hasFlatRepresentative K a b i hamp) fun F hb hF e ↦ ?_
  obtain ⟨A, hA, hAa, hAb, ⟨eA⟩⟩ := hamp
  exact cokernel_flat_of_hasFlatRepresentative F a b
    ⟨b, (CochainComplex.isStrictlyLE_iff F b).1 hb⟩ (fun i ↦ have := hF i; inferInstance)
    ⟨A, hA, hAa, hAb, ⟨e ≪≫ eA⟩⟩

/-- An object of `D(R)` is perfect if and only if it is pseudo-coherent and has a flat
representative in some interval. A pseudo-coherent object with a flat representative in `[a, b]` is
represented by a complex of finite projective modules in these degrees. -/
@[stacks 0658,
  sga "5 VIII 8.1" "commutative rings only",
  sga "6 I 5.8.1" "module over a ring",
  sga "6 I 5.8" "special case"]
theorem isPerfect_iff_pseudoCoherent_and_finiteTorDimension
    (K : DerivedCategory (ModuleCat.{max u v} R)) :
    (IsPerfect K ↔ PseudoCoherence.IsPseudoCoherent K ∧ ∃ a b : ℤ, HasFlatRepresentative K a b) ∧
      ∀ a b : ℤ, PseudoCoherence.IsPseudoCoherent K → HasFlatRepresentative K a b →
        ∃ E : CochainComplex (ModuleCat.{max u v} R) ℤ,
          (∀ i : ℤ, Module.Finite R (E.X i) ∧ Module.Projective R (E.X i)) ∧
            E.IsStrictlyGE a ∧ E.IsStrictlyLE b ∧ Nonempty (K ≅ DerivedCategory.Q.obj E) := by
  refine ⟨⟨fun h ↦ ⟨isPseudoCoherent_of_isPerfect K h, ?_⟩, fun ⟨hK, a, b, hamp⟩ ↦ ?_⟩,
    exists_finiteProjective_representative K⟩
  · obtain ⟨P, a, b, ha, hb, -, hp, e⟩ := h
    exact ⟨a, b, P, fun i ↦ have := hp i; inferInstance, ha, hb, e⟩
  · obtain ⟨E, hE, ha, hb, e⟩ := exists_finiteProjective_representative K a b hK hamp
    exact ⟨E, a, b, ha, hb, fun i ↦ (hE i).1, fun i ↦ (hE i).2, e⟩

end TorDimension

end DCAG.Perfect
