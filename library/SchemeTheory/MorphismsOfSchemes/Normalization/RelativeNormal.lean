/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Normalization/RelativeNormal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Normalization
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Topology.Irreducible
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.MorphismsOfSchemes.Birational.IsoOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.Tags.StacksAttribute

/-!
# Relative normalization in a normal scheme

Let `f : X ⟶ Y` be quasi-compact and quasi-separated, let `X` be normal and assume that every
quasi-compact open of `X` has finitely many irreducible components. Then the normalization
`f.normalization` of `Y` in `X` is a disjoint union of integral normal schemes, and the dominant
morphism `f.toNormalization` induces a bijection on irreducible components.

## Main results

* `AlgebraicGeometry.isNormal_normalization`: the normalization of `Y` in `X` is normal.

## Implementation notes

Over an affine open `U` of `Y` the normalization is the spectrum of the integral closure `A'` of
`A = Γ(Y, U)` in `B = Γ(X, f⁻¹U)`. The preimage `f⁻¹U` is quasi-compact and normal, so it is a
coproduct of finitely many normal integral schemes, whence `B` is a finite product of normal
domains. The integral closure in a finite product is the product of the integral closures, and
the integral closure in a normal domain is a normal domain, so `A'` is a finite product of normal
domains and the normalization over `U` is a coproduct of finitely many normal integral schemes.
This yields a cover of the normalization by irreducible opens indexed by the same finite set that
indexes the decomposition of `f⁻¹U`.

The bijection on irreducible components is then purely topological. A scheme covered by pairwise
disjoint nonempty irreducible opens has those opens' closures as its irreducible components, so
the bijection is built from the local comparison of two such covers across the dominant map
`f.toNormalization`: the image of each member of the cover downstairs is contained in a unique
member upstairs, dominance makes this assignment surjective, and the index set is finite, so it is
a bijection whose members have the same closures.

## References

* [Stacks Project, Tag 035L](https://stacks.math.columbia.edu/tag/035L)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

/-! ### Integral elements of a product of finitely many algebras -/

section IntegralClosurePi

variable {A : Type*} [CommRing A] {ι : Type*} {B : ι → Type*} [∀ i, CommRing (B i)]
  [∀ i, Algebra A (B i)]

/-- Polynomial evaluation in a product of algebras is computed componentwise. -/
private theorem aeval_pi_apply (x : ∀ i, B i) (p : Polynomial A) (j : ι) :
    Polynomial.aeval x p j = Polynomial.aeval (x j) p := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial n a => simp [Polynomial.aeval_monomial]

/-- An element of a product of finitely many algebras is integral as soon as each of its
components is: the product of monic polynomials annihilating the components annihilates it. -/
private theorem isIntegral_pi [Finite ι] {x : ∀ i, B i} (hx : ∀ i, IsIntegral A (x i)) :
    IsIntegral A x := by
  classical
  cases nonempty_fintype ι
  choose p hp hp0 using hx
  refine ⟨∏ i, p i, Polynomial.monic_prod_of_monic _ _ fun i _ ↦ hp i, ?_⟩
  rw [← Polynomial.aeval_def]
  funext j
  simp only [Pi.zero_apply, aeval_pi_apply, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
  rw [Polynomial.aeval_def]
  exact hp0 j

/-- The integral closure of `A` in a product of finitely many `A`-algebras is the product of the
integral closures. -/
@[ega "II 6.3.6" "special case"]
private def integralClosurePiAlgEquiv [Finite ι] :
    integralClosure A (∀ i, B i) ≃ₐ[A] ∀ i, integralClosure A (B i) := by
  refine AlgEquiv.ofBijective
    (AlgHom.pi fun i ↦ ((Pi.evalAlgHom A B i).comp
      (integralClosure A (∀ i, B i)).val).codRestrict _ fun x ↦ ?_) ⟨?_, ?_⟩
  · exact (mem_integralClosure_iff _ _).2
      (((mem_integralClosure_iff _ _).1 x.2).map (Pi.evalAlgHom A B i))
  · intro x y h
    exact Subtype.ext (funext fun i ↦
      congrArg (fun z : ∀ i, integralClosure A (B i) ↦ (z i : B i)) h)
  · intro y
    refine ⟨⟨fun i ↦ (y i : B i),
      isIntegral_pi fun i ↦ (mem_integralClosure_iff _ _).1 (y i).2⟩, ?_⟩
    exact funext fun i ↦ Subtype.ext rfl

end IntegralClosurePi

/-! ### Covers by pairwise disjoint irreducible opens -/

section IrredCover

variable {T : Type*} [TopologicalSpace T]

/-- A family of pairwise disjoint nonempty irreducible open sets whose union is `W`. -/
private structure IrredCover {ι : Type*} (R : ι → Set T) (W : Set T) : Prop where
  /-- Each member is open. -/
  isOpen : ∀ i, IsOpen (R i)
  /-- Each member is irreducible, in particular nonempty. -/
  isIrreducible : ∀ i, IsIrreducible (R i)
  /-- Distinct members are disjoint. -/
  disjoint : Pairwise (Function.onFun Disjoint R)
  /-- The members cover `W`. -/
  iUnion_eq : ⋃ i, R i = W

end IrredCover

/-! ### Decomposing an open subscheme as a coproduct -/

namespace AlgebraicGeometry

/-- The images of the summands of a decomposition of an open subscheme as a coproduct of
irreducible schemes cover that open by pairwise disjoint irreducible opens. -/
private theorem exists_irredCover_of_iso_sigma {X : Scheme.{u}} (V : X.Opens) {ι : Type u}
    (Z : ι → Scheme.{u}) (hZ : ∀ i, IrreducibleSpace (Z i)) (e : V.toScheme ≅ ∐ Z) :
    ∃ R : ι → Set X, IrredCover R (V : Set X) := by
  let φ : (∐ Z : Scheme.{u}) ⟶ X := e.inv ≫ V.ι
  have hbase : ∀ i, IsIrreducible (Set.range (Sigma.ι Z i).base) := by
    intro i
    have := hZ i
    simpa using (IrreducibleSpace.isIrreducible_univ (Z i)).image _
      (Sigma.ι Z i).continuous.continuousOn
  refine ⟨fun i ↦ φ.base '' Set.range (Sigma.ι Z i).base, fun i ↦ ?_, fun i ↦ ?_, ?_, ?_⟩
  · exact φ.isOpenEmbedding.isOpenMap _ (Sigma.ι Z i).isOpenEmbedding.isOpen_range
  · exact (hbase i).image _ φ.continuous.continuousOn
  · intro i j hij
    refine Set.disjoint_image_of_injective φ.isOpenEmbedding.injective ?_
    exact Opens.coe_disjoint.2 (disjoint_opensRange_sigmaι Z i j hij)
  · have huniv : ⋃ i, Set.range (Sigma.ι Z i).base = (Set.univ : Set (∐ Z : Scheme.{u})) := by
      refine Set.eq_univ_of_forall fun x ↦ ?_
      obtain ⟨⟨i, z⟩, rfl⟩ := (sigmaMk Z).surjective x
      exact Set.mem_iUnion.2 ⟨i, z, (sigmaMk_mk Z i z).symm⟩
    rw [← Set.image_iUnion, huniv, Set.image_univ, ← V.range_ι]
    have hsurj : Function.Surjective e.inv.base := e.inv.homeomorph.surjective
    ext x
    simp only [Set.mem_range]
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨e.inv.base z, (Scheme.Hom.comp_apply _ _ _).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, hz⟩ := hsurj w
      exact ⟨z, by rw [Scheme.Hom.comp_apply, hz]⟩

/-- A coproduct of nonempty schemes whose underlying space is quasi-compact has a finite index
type. -/
private theorem finite_of_compactSpace_sigma {ι : Type u} (Z : ι → Scheme.{u})
    [CompactSpace (∐ Z : Scheme.{u})] (hZ : ∀ i, Nonempty (Z i)) : Finite ι := by
  have : CompactSpace (Σ i, Z i) := (sigmaMk Z).symm.compactSpace
  obtain ⟨s, t, hs, -, heq⟩ :=
    (isCompact_univ : IsCompact (Set.univ : Set (Σ i, Z i))).sigma_exists_finite_sigma_eq Set.univ
  refine Set.finite_univ_iff.mp (hs.subset fun i _ ↦ ?_)
  obtain ⟨z⟩ := hZ i
  exact (show (⟨i, z⟩ : Σ i, Z i) ∈ s.sigma t from heq.symm ▸ Set.mem_univ _).1

/-- The ring of global sections of a coproduct of finitely many schemes is the product of the
rings of global sections of the summands. -/
private theorem nonempty_ringEquiv_pi_of_iso_sigma {W : Scheme.{u}} {ι : Type u} [Finite ι]
    (Z : ι → Scheme.{u}) (e : W ≅ ∐ Z) : Nonempty (Γ(W, ⊤) ≃+* ∀ i, Γ(Z i, ⊤)) := by
  classical
  let hΓ : IsColimit (Cofan.mk (Scheme.Γ.rightOp.obj (∐ Z))
      (fun i ↦ Scheme.Γ.rightOp.map (Sigma.ι Z i))) :=
    isColimitCofanMkObjOfIsColimit Scheme.Γ.rightOp Z (Sigma.ι Z) (coproductIsCoproduct Z)
  let cPi : Cofan (fun i ↦ Scheme.Γ.rightOp.obj (Z i)) :=
    Cofan.mk (Opposite.op (CommRingCat.of (∀ i, Γ(Z i, ⊤))))
      (fun i ↦ show Scheme.Γ.rightOp.obj (Z i) ⟶
          Opposite.op (CommRingCat.of (∀ i, Γ(Z i, ⊤))) from
        (CommRingCat.ofHom (Pi.evalRingHom (fun i ↦ Γ(Z i, ⊤)) i)).op)
  let hPi : IsColimit cPi := by
    refine Cofan.IsColimit.mk cPi (fun t ↦
      (CommRingCat.ofHom (RingHom.pi fun i ↦ (t.inj i).unop.hom)).op) ?_ ?_
    · intro t i
      apply Quiver.Hom.unop_inj
      ext x
      rfl
    · intro t m hm
      apply Quiver.Hom.unop_inj
      ext x
      funext i
      exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (congrArg Quiver.Hom.unop (hm i))) x
  exact ⟨((Scheme.Γ.mapIso e.op).symm ≪≫
    ((hΓ.coconePointUniqueUpToIso hPi).unop).symm).commRingCatIsoToRingEquiv⟩

/-- If a ring is, as an `A`-algebra, isomorphic to a product of finitely many normal domains,
then the integral closure of `A` in it is isomorphic to a product of finitely many normal
domains. -/
private theorem exists_ringEquiv_pi_integralClosure {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] {ι : Type u} [Finite ι] (C : ι → Type u) [∀ i, CommRing (C i)]
    (hC : ∀ i, IsNormalDomain (C i)) (e : B ≃+* ∀ i, C i) :
    ∃ (D : ι → Type u) (_ : ∀ i, CommRing (D i)) (_ : ∀ i, IsNormalDomain (D i)),
      Nonempty (integralClosure A B ≃+* ∀ i, D i) := by
  let : ∀ i, Algebra A (C i) := fun i ↦
    ((Pi.evalRingHom C i).comp (e.toRingHom.comp (algebraMap A B))).toAlgebra
  exact ⟨fun i ↦ ↥(integralClosure A (C i)), fun i ↦ inferInstance,
    fun i ↦ integralClosure_isNormalDomain (hC i),
    ⟨((AlgEquiv.ofRingEquiv (f := e) fun _ ↦ funext fun _ ↦ rfl).mapIntegralClosure.trans
      integralClosurePiAlgEquiv).toRingEquiv⟩⟩

/-- Normality transports backwards along an isomorphism of schemes. -/
private theorem isNormal_of_iso_aux {W W' : Scheme.{u}} (e : W ≅ W') (h : IsNormal W') :
    IsNormal W :=
  isNormal_of_openCover
    (Scheme.coverOfIsIso.{u, u} (P := @IsOpenImmersion) e.inv) fun _ ↦ h

/-! ### The local structure of the relative normalization -/

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]

/-- Over an affine open `U` of `Y`, the preimage of `U` in `X` and the preimage of `U` in the
normalization of `Y` in `X` are both covered by pairwise disjoint irreducible opens indexed by
one finite set, and the latter preimage is normal. -/
private theorem exists_irredCover_pair [IsNormal X]
    (hX : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite)
    (U : Y.affineOpens) :
    ∃ (ι : Type u) (_ : Finite ι) (R : ι → Set X) (S : ι → Set f.normalization),
      IrredCover R ((f ⁻¹ᵁ U.1 : X.Opens) : Set X) ∧
        IrredCover S ((f.fromNormalization ⁻¹ᵁ U.1 : f.normalization.Opens) :
          Set f.normalization) ∧
        IsNormal (f.fromNormalization ⁻¹ᵁ U.1).toScheme := by
  classical
  let : Algebra Γ(Y, U.1) Γ(X, f ⁻¹ᵁ U.1) := (f.app U.1).hom.toAlgebra
  have hVc : IsCompact ((f ⁻¹ᵁ U.1 : X.Opens) : Set X) := f.isCompact_preimage U.2.isCompact
  have : Finite (irreducibleComponents (f ⁻¹ᵁ U.1).toScheme) := (hX _ hVc).to_subtype
  have hVfin : ∀ O : (f ⁻¹ᵁ U.1).toScheme.Opens,
      IsCompact ((O : (f ⁻¹ᵁ U.1).toScheme.Opens) : Set (f ⁻¹ᵁ U.1).toScheme) →
      (irreducibleComponents ((O : (f ⁻¹ᵁ U.1).toScheme.Opens) :
        Set (f ⁻¹ᵁ U.1).toScheme)).Finite := fun O _ ↦
    @Set.toFinite _ _ (finite_irreducibleComponents_opens (X := (f ⁻¹ᵁ U.1).toScheme) O)
  obtain ⟨ι, Z, hZn, hZi, ⟨eV⟩⟩ := (isNormal_iff_exists_iso_coproduct hVfin).mp inferInstance
  have hZirr : ∀ i, IrreducibleSpace (Z i) := fun i ↦ have := hZi i; inferInstance
  have : CompactSpace (f ⁻¹ᵁ U.1).toScheme := isCompact_iff_compactSpace.1 hVc
  have : CompactSpace (∐ Z : Scheme.{u}) := eV.hom.homeomorph.compactSpace
  have hιfin : Finite ι := finite_of_compactSpace_sigma Z fun i ↦ (hZirr i).toNonempty
  obtain ⟨R, hR⟩ := exists_irredCover_of_iso_sigma (f ⁻¹ᵁ U.1) Z hZirr eV
  obtain ⟨eB0⟩ := nonempty_ringEquiv_pi_of_iso_sigma Z eV
  have hCnormal : ∀ i, IsNormalDomain (Γ(Z i, ⊤) : Type u) := by
    intro i
    have := hZi i
    have := hZn i
    have : Nonempty (⊤ : (Z i).Opens) := ⟨⟨Nonempty.some inferInstance, trivial⟩⟩
    have : IsDomain Γ(Z i, ⊤) := IsIntegral.component_integral ⊤
    exact ⟨inferInstance, normal_globalSections (Z i)⟩
  obtain ⟨D, hDring, hDnormal, ⟨eD⟩⟩ :=
    exists_ringEquiv_pi_integralClosure (A := Γ(Y, U.1)) (B := Γ(X, f ⁻¹ᵁ U.1))
      (fun i ↦ (Γ(Z i, ⊤) : Type u)) hCnormal
      ((((f ⁻¹ᵁ U.1).topIso).symm.commRingCatIsoToRingEquiv).trans eB0)
  let := hDring
  have hDdom : ∀ i, IsDomain (D i) := fun i ↦ (hDnormal i).isDomain
  have hDic : ∀ i, IsIntegrallyClosed (D i) := fun i ↦ (hDnormal i).isIntegrallyClosed
  let eU' : (f.fromNormalization ⁻¹ᵁ U.1).toScheme ≅ (∐ fun i ↦ Spec (CommRingCat.of (D i))) :=
    relativeNormalizationPreimageIso f U.1 U.2 ≪≫
      (Scheme.Spec.mapIso eD.toCommRingCatIso.op).symm ≪≫
      (asIso (sigmaSpec fun i ↦ CommRingCat.of (D i))).symm
  have hSpecIrr : ∀ i, IrreducibleSpace (Spec (CommRingCat.of (D i))) := by
    intro i
    have : AlgebraicGeometry.IsIntegral (Spec (CommRingCat.of (D i))) := inferInstance
    infer_instance
  obtain ⟨S, hS⟩ := exists_irredCover_of_iso_sigma (f.fromNormalization ⁻¹ᵁ U.1) _ hSpecIrr eU'
  exact ⟨ι, hιfin, R, S, hR, hS, isNormal_of_iso_aux eU' (isNormal_sigma _ fun i ↦
    isNormal_spec_of_isNormalRing (IsNormalRing.of_isIntegrallyClosed (D i)))⟩

/-! ### Normality of the relative normalization -/

/-- The normalization of `Y` in `X` is normal when `X` is normal and its quasi-compact opens have
finitely many irreducible components. -/
theorem isNormal_normalization [IsNormal X]
    (hX : ∀ V : X.Opens, IsCompact (V : Set X) → (irreducibleComponents V).Finite) :
    IsNormal f.normalization := by
  have h : IsNormal f.normalization ↔
      ∃ (I : Type u) (W : I → f.normalization.Opens),
        IsOpenCover W ∧ ∀ i, IsNormal (W i).toScheme :=
    (isNormal_tfae _).out 1 4
  refine h.mpr ⟨Y.affineOpens, fun U ↦ f.fromNormalization ⁻¹ᵁ U.1, IsOpenCover.mk ?_, fun U ↦ ?_⟩
  · refine top_unique fun z _ ↦ ?_
    obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
      Y.isBasis_affineOpens.exists_subset_of_mem_open
        (Set.mem_univ (f.fromNormalization z)) isOpen_univ
    exact Opens.mem_iSup.2 ⟨⟨V, hV⟩, hzV⟩
  · obtain ⟨ι, -, R, S, -, -, hn⟩ := exists_irredCover_pair f hX U
    exact hn

end AlgebraicGeometry
