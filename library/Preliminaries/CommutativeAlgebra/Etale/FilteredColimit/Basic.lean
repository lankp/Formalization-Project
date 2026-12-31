/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Etale/FilteredColimit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.Etale.Weakly
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.CategoryTheory.MorphismProperty.Ind
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Preliminaries.Tags.EgaSgaAttribute
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation

/-!
# Filtered colimits of étale ring maps

An `R`-algebra is *ind-étale* if it is a filtered colimit of étale `R`-algebras.

## Main definitions

* `CommRingCat.etale`: étale ring maps, as a morphism property.

## Main results

* `HenselianLocalRing.existsUnique_algHom_comp_of_ind_etale`: maps from an ind-étale algebra to a
  henselian local ring are determined by the maps to the residue field.
* `CommRingCat.preIndSpreads_etale`: an étale algebra over a filtered colimit of rings is the base
  change of an étale algebra over one of them.
* `CommAlgCat.ind_etale_iff_ind_algebraMap`: an algebra is ind-étale if and only if its structure
  map is.
* `CommAlgCat.ind_etale_of_isPushout`: ind-étale algebras are stable under base change.
* `CommAlgCat.ind_etale_of_comp`: if `B` and `C` are ind-étale over `A`, then every map `B → C` of
  `A`-algebras is ind-étale.
* `CommAlgCat.ind_etale_comp`: ind-étale maps are stable under composition.

## References

* [Stacks Project, Tag 08HS](https://stacks.math.columbia.edu/tag/08HS)
* [Stacks Project, Tag 0BSH](https://stacks.math.columbia.edu/tag/0BSH)
* [Stacks Project, Tag 0BSI](https://stacks.math.columbia.edu/tag/0BSI)
-/

@[expose] public section

open CategoryTheory

universe u

/-! ### Maps to henselian local rings -/

section

universe v w

open IsLocalRing DCAG.Henselian.EtaleLifting

/-- Let `f : S → K` be a surjection of a local ring onto a field. Then `β ∘ f` is the residue map of
`S` for some `β : K → κ(S)`. -/
private theorem exists_ringHom_comp_eq_residue {S K : Type*} [CommRing S] [IsLocalRing S] [Field K]
    (f : S →+* K) (hf : Function.Surjective f) :
    ∃ β : K →+* ResidueField S, β.comp f = residue S := by
  have _ : IsLocalHom f := hf.isLocalHom f
  have hbij : Function.Bijective (ResidueField.lift f) :=
    ⟨(ResidueField.lift f).injective,
      .of_comp (g := residue S) (by simpa [Function.comp_def] using hf)⟩
  refine ⟨((RingEquiv.ofBijective _ hbij).symm : K →+* ResidueField S), RingHom.ext fun x ↦ ?_⟩
  simp only [RingHom.comp_apply, RingEquiv.coe_toRingHom]
  exact (RingEquiv.ofBijective (ResidueField.lift f) hbij).symm_apply_eq.mpr
    (ResidueField.lift_residue_apply f x).symm

/-- A ring map from `A` to a field factors through the residue field at its kernel. -/
private theorem exists_ringHom_comp_algebraMap_eq {A K : Type*} [CommRing A] [Field K]
    (p : A →+* K) [(RingHom.ker p).IsPrime] :
    ∃ α : (RingHom.ker p).ResidueField →+* K,
      α.comp (algebraMap A (RingHom.ker p).ResidueField) = p := by
  have h : (RingHom.ker p).primeCompl ≤ Submonoid.comap p (IsUnit.submonoid K) := fun x hx ↦ by
    simp only [Submonoid.mem_comap, IsUnit.mem_submonoid_iff, isUnit_iff_ne_zero]
    simpa [RingHom.mem_ker] using (hx : x ∉ RingHom.ker p)
  exact ⟨Ideal.ResidueField.lift _ p le_rfl h,
    RingHom.ext (Ideal.ResidueField.lift_algebraMap _ p le_rfl h)⟩

/-- If `f : A → S` induces a map of residue fields at a prime `q`, then `q = f⁻¹(𝔪_S)`. -/
private theorem comap_maximalIdeal_eq_of_inducesResidueMap {A S : Type*} [CommRing A] [CommRing S]
    [IsLocalRing S] {q : Ideal A} [q.IsPrime] {f : A →+* S} {τ : q.ResidueField →+* ResidueField S}
    (h : InducesResidueMap q f τ) : q = (maximalIdeal S).comap f :=
  calc q = RingHom.ker (algebraMap A q.ResidueField) := (Ideal.ker_algebraMap_residueField q).symm
    _ = RingHom.ker (τ.comp (algebraMap A q.ResidueField)) :=
        (RingHom.ker_comp_of_injective _ τ.injective).symm
    _ = RingHom.ker ((residue S).comp f) := by rw [h]
    _ = (maximalIdeal S).comap f := by rw [← RingHom.comap_ker, ker_residue]

/-- Let `p : A → K` and `p' : S → K` be maps of `R`-algebras to a field, with `S` local and `p'`
surjective, and suppose that `ker p` lies over `𝔪_S ∩ R`. Then there is an isomorphism of residue
fields such that a map `f : A → S` over `R` pulls `𝔪_S` back to `ker p` and induces it if and only
if `p' ∘ f = p`. -/
private theorem exists_residueDatum {R A : Type u} {S : Type v} {K : Type w} [CommRing R]
    [CommRing A] [CommRing S] [Field K] [Algebra R A] [Algebra R S] [Algebra R K] [IsLocalRing S]
    (p : A →ₐ[R] K) (p' : S →ₐ[R] K) (hp' : Function.Surjective p')
    [(RingHom.ker (p : A →+* K)).IsPrime]
    (hpq : (maximalIdeal S).comap (algebraMap R S)
      = (RingHom.ker (p : A →+* K)).comap (algebraMap R A)) :
    ∃ τ : (RingHom.ker (p : A →+* K)).ResidueField →+* ResidueField S,
      τ.comp (residueFieldMapFib ((maximalIdeal S).comap (algebraMap R S))
          (RingHom.ker (p : A →+* K)) hpq)
          = residueFieldMapBase ((maximalIdeal S).comap (algebraMap R S)) rfl ∧
        ∀ f : A →ₐ[R] S, (RingHom.ker (p : A →+* K) = (maximalIdeal S).comap (f : A →+* S) ∧
          InducesResidueMap (RingHom.ker (p : A →+* K)) (f : A →+* S) τ) ↔ p'.comp f = p := by
  obtain ⟨β, hβ⟩ := exists_ringHom_comp_eq_residue (p' : S →+* K) hp'
  obtain ⟨α, hα⟩ := exists_ringHom_comp_algebraMap_eq (p : A →+* K)
  have hβapp : ∀ x : S, β (p' x) = residue S x := fun x ↦ RingHom.congr_fun hβ x
  have hαapp : ∀ a : A, α (algebraMap A (RingHom.ker (p : A →+* K)).ResidueField a) = p a :=
    fun a ↦ RingHom.congr_fun hα a
  refine ⟨β.comp α, Ideal.ResidueField.ringHom_ext (RingHom.ext fun r ↦ ?_), fun f ↦ ?_⟩
  · simp only [RingHom.comp_apply, residueFieldMapFib_algebraMap,
      residueFieldMapBase_algebraMap]
    rw [hαapp, p.commutes, ← p'.commutes, hβapp]
  · rw [and_iff_right_of_imp comap_maximalIdeal_eq_of_inducesResidueMap]
    refine (RingHom.ext_iff.trans <| forall_congr' fun a ↦ ?_).trans AlgHom.ext_iff.symm
    simp only [RingHom.comp_apply, AlgHom.comp_apply, AlgHom.coe_toRingHom, hαapp, ← hβapp]
    exact β.injective.eq_iff.trans eq_comm

/-- Let `A` be a filtered colimit of étale `R`-algebras, `S` a henselian local `R`-algebra and
`p' : S → K` a surjection of `R`-algebras onto a field. Then every map `p : A → K` of `R`-algebras
lifts to exactly one map `A → S` of `R`-algebras. -/
@[ega "IV 18.6.2" "more general"]
theorem HenselianLocalRing.existsUnique_algHom_comp_of_ind_etale {R : Type u} [CommRing R]
    {A : Type u} [CommRing A] [Algebra R A] {S : Type v} [CommRing S] [Algebra R S]
    [HenselianLocalRing S]
    (hA : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R A))
    {K : Type w} [Field K] [Algebra R K] (p : A →ₐ[R] K) (p' : S →ₐ[R] K)
    (hp' : Function.Surjective p') :
    ∃! f : A →ₐ[R] S, p'.comp f = p := by
  have : (RingHom.ker (p : A →+* K)).IsPrime := RingHom.ker_isPrime _
  have hpq : (maximalIdeal S).comap (algebraMap R S)
      = (RingHom.ker (p : A →+* K)).comap (algebraMap R A) := by
    rw [← ker_eq_maximalIdeal (p' : S →+* K) hp', RingHom.comap_ker, RingHom.comap_ker,
      AlgHom.comp_algebraMap, AlgHom.comp_algebraMap]
  obtain ⟨τ, hτ, hiff⟩ := exists_residueDatum p p' hp' hpq
  have hAU : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R (ULift.{u} A)) :=
    ((CommAlgCat.etale.{u} R).ind.{u}).prop_of_iso
      (CommAlgCat.isoMk (ULift.algEquiv (R := R) (A := A)).symm) hA
  exact ⟨DCAG.Henselian.EtaleLifting.algHom hAU _ rfl _ hpq τ hτ,
    (hiff _).mp (DCAG.Henselian.EtaleLifting.algHom_spec hAU _ rfl _ hpq τ hτ),
    fun g hg ↦ DCAG.Henselian.EtaleLifting.algHom_unique hAU _ rfl _ hpq τ hτ g ((hiff g).mpr
      hg)⟩

end

/-! ### Ind-étale ring maps -/

section

open Limits TensorProduct

namespace CommRingCat

/-- The morphism property of étale ring maps. -/
def etale : MorphismProperty CommRingCat.{u} :=
  RingHom.toMorphismProperty fun f ↦ f.Etale

/-- The class of étale ring maps respects isomorphisms. -/
instance : (etale.{u}).RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

/-- A composite of étale ring maps is étale. -/
instance : (etale.{u}).IsStableUnderComposition where
  comp_mem _ _ hf hg := RingHom.Etale.stableUnderComposition _ _ hf hg

/-- Étale ring maps are stable under cobase change. -/
instance : (etale.{u}).IsStableUnderCobaseChange := by
  rw [etale, RingHom.isStableUnderCobaseChange_toMorphismProperty_iff]
  exact RingHom.Etale.isStableUnderBaseChange

/-- Étale ring maps are finitely presentable morphisms. -/
lemma etale_le_isFinitelyPresentable :
    etale.{u} ≤ MorphismProperty.isFinitelyPresentable.{u} CommRingCat.{u} := fun _ _ f hf ↦
  CommRingCat.isFinitelyPresentable_hom f (RingHom.Etale.iff_flat_and_formallyUnramified.mp hf).2.2

end CommRingCat

/-- A ring of finite presentation over `ℤ` is a finitely presentable object of `CommRingCat`. -/
lemma isFinitelyPresentable_of_finitePresentation (R : CommRingCat.{u})
    (h : Algebra.FinitePresentation ℤ R) : IsFinitelyPresentable.{u} R := by
  have := Cardinal.fact_isRegular_aleph0.{u}
  have hfp : (CommRingCat.isInitial.to R).hom.FinitePresentation := by
    rw [CommRingCat.isInitial.hom_ext (CommRingCat.isInitial.to R)
      (CommRingCat.ofHom ((algebraMap ℤ R).comp ULift.ringEquiv.toRingHom)),
      CommRingCat.hom_ofHom]
    exact (RingHom.finitePresentation_algebraMap.mpr h).comp
      (.of_bijective ULift.ringEquiv.bijective)
  have : IsFinitelyPresentable.{u} (Under.mk (CommRingCat.isInitial.to R)) :=
    CommRingCat.isFinitelyPresentable_under _ _ hfp
  have : (Under.forget (CommRingCat.of (ULift.{u} ℤ))).IsEquivalence := by
    rw [← Under.equivalenceOfIsInitial_functor CommRingCat.isInitial]
    infer_instance
  exact isCardinalPresentable_of_isEquivalence (Under.mk (CommRingCat.isInitial.to R)) _
    (Under.forget _)

/-- If `T ≃ S ⊗[R] E` as `S`-algebras, then `T` is the pushout of `S` and `E` over `R` in
`CommRingCat`. -/
@[ega "IV 8.2.7" "special case"]
lemma isPushout_of_algEquiv_tensorProduct (R S E T : Type u) [CommRing R] [CommRing S]
    [CommRing E] [CommRing T] [Algebra R S] [Algebra R E] [Algebra S T]
    (e : T ≃ₐ[S] S ⊗[R] E) :
    IsPushout (CommRingCat.ofHom (algebraMap R S)) (CommRingCat.ofHom (algebraMap R E))
      (CommRingCat.ofHom (algebraMap S T))
      (CommRingCat.ofHom (e.symm.toRingEquiv.toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := R) (A := S) (B := E)).toRingHom)) :=
  (CommRingCat.isPushout_tensorProduct R S E).of_iso (Iso.refl _) (Iso.refl _) (Iso.refl _)
    e.symm.toRingEquiv.toCommRingCatIso (by simp) (by simp)
    (by ext x; exact e.symm.commutes x) (by simp)

/-- Let `B` be the colimit of a filtered diagram `(B_i)` of rings and `B → E` étale. Then `E` is the
base change of an étale `B_i`-algebra for some `i`. -/
instance CommRingCat.preIndSpreads_etale : MorphismProperty.PreIndSpreads.{u} etale.{u} where
  exists_isPushout {J _ _ D c} hc T f (hf : f.hom.Etale) := by
    algebraize [f.hom]
    obtain ⟨A₀, E₀, _, _, hfg, hE, ⟨e⟩⟩ :=
      Algebra.Etale.exists_subalgebra_fg ℤ (c.pt : Type u) (T : Type u)
    have : IsFinitelyPresentable.{u} (CommRingCat.of ↥A₀) :=
      isFinitelyPresentable_of_finitePresentation _
        (Algebra.FinitePresentation.of_finiteType.mp ⟨A₀.fg_top.mpr hfg⟩)
    obtain ⟨j, ψ, hψ⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc
      (CommRingCat.ofHom (algebraMap ↥A₀ (c.pt : Type u)))
    have s := isPushout_of_algEquiv_tensorProduct ↥A₀ (c.pt : Type u) E₀ (T : Type u) e
    rw [← hψ] at s
    exact ⟨j, _, _, _, IsPushout.of_left' s (IsPushout.of_hasPushout ψ _),
      CommRingCat.etale.pushout_inl ψ _ (RingHom.etale_algebraMap.mpr hE)⟩

/-- Let `R → A → B` be ring maps. If `A` and `B` are filtered colimits of étale `R`-algebras, then
`B` is a filtered colimit of étale `A`-algebras. -/
instance CommRingCat.hasOfPrecompProperty_ind_etale :
    (MorphismProperty.ind.{u} etale.{u}).HasOfPrecompProperty
      (MorphismProperty.ind.{u} etale.{u}) where
  of_precomp {R A B} f g hf hfg := by
    rw [MorphismProperty.ind_iff_exists etale_le_isFinitelyPresentable] at hfg ⊢
    intro C p q hp hpq
    obtain ⟨J, _, _, D, s, t, ht, h⟩ := hf
    -- `C` is the base change of a finitely presented algebra `C'` over some `D j`.
    obtain ⟨j, C', p', a, hp', hC⟩ :=
      (exists_isPushout_and_exists_eq_comp_and_exists_comp_eq_of_isColimit ht).1 C p
        ((CommRingCat.isFinitelyPresentable_under_tfae (Under.mk p)).out 2 1 |>.1 hp)
    have hD : (s.app j).hom.FinitePresentation :=
      (RingHom.Etale.iff_flat_and_formallyUnramified.mp (h j).1).2.2
    -- The map `C' → B` factors through an étale `R`-algebra `W`, which is étale over `D j`.
    obtain ⟨W, u, v, huv, hW⟩ := hfg (s.app j ≫ p') (a ≫ q)
      (CommRingCat.isFinitelyPresentable_hom _ (hp'.comp hD)) (by
        rw [Category.assoc, reassoc_of% hC.w, hpq, reassoc_of% (h j).2])
    have hu : etale (p' ≫ u) := by
      refine RingHom.Etale.of_comp (f := (s.app j).hom) (RingHom.Etale.formallyUnramified _ (h j).1)
        (RingHom.FiniteType.of_finitePresentation hD) ?_
      exact hW
    have hv : t.app j ≫ g = (p' ≫ u) ≫ v := by
      rw [Category.assoc, huv, reassoc_of% hC.w, hpq]
    refine ⟨pushout (t.app j) (p' ≫ u), hC.desc (u ≫ pushout.inr _ _) (pushout.inl _ _) ?_,
      pushout.desc g v hv, hC.hom_ext ?_ ?_, ?_⟩
    · rw [← Category.assoc, pushout.condition]
    · simp [huv]
    · simp [hpq]
    · rw [hC.inr_desc]
      exact etale.pushout_inl _ _ hu

namespace CommAlgCat

/-- An algebra is ind-étale if and only if its structure map is. -/
theorem ind_etale_iff_ind_algebraMap {R Λ : Type u} [CommRing R] [CommRing Λ] [Algebra R Λ] :
    (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R Λ) ↔
      MorphismProperty.ind.{u} CommRingCat.etale.{u}
        (CommRingCat.ofHom (algebraMap R Λ)) := by
  have hinv : (CommAlgCat.etale.{u} R) = (CommRingCat.etale.{u}).underObj.inverseImage
      (commAlgCatEquivUnder (CommRingCat.of R)).functor := by
    ext S
    change Algebra.Etale R S ↔ RingHom.Etale (algebraMap R S)
    rw [RingHom.etale_algebraMap]
  rw [MorphismProperty.ind_iff_ind_underMk,
    ← ObjectProperty.ind_iff_of_equivalence (CommRingCat.etale.{u}).underObj
      (commAlgCatEquivUnder (CommRingCat.of R)) (Under.mk (CommRingCat.ofHom (algebraMap R Λ))),
    ← hinv]
  exact (ObjectProperty.ind.{u} (CommAlgCat.etale.{u} R)).prop_iff_of_iso
    ((commAlgCatEquivUnder (CommRingCat.of R)).unitIso.app (CommAlgCat.of R Λ))

/-- Let `S' = S ⊗[R] R'`. If `R'` is a filtered colimit of étale `R`-algebras, then `S'` is a
filtered colimit of étale `S`-algebras. -/
@[stacks 0BSH, stacks 097J]
theorem ind_etale_of_isPushout (R S R' S' : Type u) [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra R S'] [Algebra S S']
    [Algebra R' S'] [IsScalarTower R S S'] [IsScalarTower R R' S']
    [Algebra.IsPushout R S R' S']
    (h : (CommAlgCat.etale.{u} R).ind.{u} (CommAlgCat.of R R')) :
    (CommAlgCat.etale.{u} S).ind.{u} (CommAlgCat.of S S') := by
  rw [ind_etale_iff_ind_algebraMap] at h ⊢
  exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (CommRingCat.isPushout_of_isPushout R S R' S') h

/-- The structure map of a tower `A → B → C` is the composite of the structure maps. -/
private lemma ofHom_algebraMap_comp (A B C : Type u) [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C] :
    CommRingCat.ofHom (algebraMap A C) =
      CommRingCat.ofHom (algebraMap A B) ≫ CommRingCat.ofHom (algebraMap B C) := by
  ext x; exact IsScalarTower.algebraMap_apply A B C x

/-- Let
`A → B → C` be ring maps. If `B` and `C` are filtered colimits of étale `A`-algebras, then `C` is
a filtered colimit of étale `B`-algebras. -/
@[stacks 08HS, stacks 097M]
theorem ind_etale_of_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (hB : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A B))
    (hC : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A C)) :
    (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B C) := by
  rw [ind_etale_iff_ind_algebraMap] at hB hC ⊢
  rw [ofHom_algebraMap_comp A B C] at hC
  exact MorphismProperty.of_precomp _ _ _ hB hC

/-- Let
`A → B → C` be ring maps. If `B` is a filtered colimit of étale `A`-algebras and `C` is a
filtered colimit of étale `B`-algebras, then `C` is a filtered colimit of étale `A`-algebras. -/
@[stacks 097K]
theorem ind_etale_comp {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    [Algebra A B] [Algebra B C] [Algebra A C] [IsScalarTower A B C]
    (hB : (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A B))
    (hC : (CommAlgCat.etale.{u} B).ind.{u} (CommAlgCat.of B C)) :
    (CommAlgCat.etale.{u} A).ind.{u} (CommAlgCat.of A C) := by
  rw [ind_etale_iff_ind_algebraMap] at hB hC ⊢
  rw [ofHom_algebraMap_comp A B C]
  have := MorphismProperty.IsStableUnderComposition.ind_of_preIndSpreads
    CommRingCat.etale_le_isFinitelyPresentable.{u}
  exact MorphismProperty.comp_mem _ _ _ hB hC

end CommAlgCat

end
