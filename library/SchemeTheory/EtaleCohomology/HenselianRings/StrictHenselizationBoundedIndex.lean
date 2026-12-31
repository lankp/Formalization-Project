/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/HenselianRings/StrictHenselizationBoundedIndex.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.Algebra.MvPolynomial.Cardinal
public import Preliminaries.SetTheory.FlatSurjective
public import SchemeTheory.EtaleCohomology.HenselianRings.StrictHenselizationLimit

/-!
# The strict henselization as a limit of a family of bounded size

Let `Spec R` be an affine open of `S` through which a geometric point factors. The strict
henselization at the point is the limit of étale neighbourhoods `Spec A`, for algebras `A` given by
presentations over `R`. The cardinality of this family has a bound in terms of `R` and the field of
the point.

## Main definitions

* `AlgebraicGeometry.EtaleNeighborhoodBoundedIndex`: the index set of the family.
* `AlgebraicGeometry.strictHenselizationBoundedConeIsLimit`: the strict henselization is the limit.

## Main results

* `AlgebraicGeometry.mk_etaleNeighborhoodBoundedIndex_le`: the bound of the cardinality.
* `AlgebraicGeometry.initial_etaleNeighborhoodBoundedFunctor`: the family is initial among all étale
  neighbourhoods.

## References

* [Stacks Project, Tag 04HX](https://stacks.math.columbia.edu/tag/04HX)
* [Stacks Project, Tag 000R](https://stacks.math.columbia.edu/tag/000R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

namespace AlgebraicGeometry

variable (E : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : E.Contains S) (s : GeometricPoint S)
  {R : CommRingCat.{u}}

/-- The `R`-algebra of a presentation by generators and relations. -/
abbrev boundedPresRing (T : FGAlgCatSkeleton (R : Type u)) : CommRingCat.{u} :=
  CommRingCat.of (T.eval.obj : Type u)

variable {S} (ι₀ : Spec R ⟶ S) [IsOpenImmersion ι₀]

/-- The morphism `Spec A ⟶ Spec R ⟶ S` for the algebra `A` of a presentation. -/
def boundedPresMap (T : FGAlgCatSkeleton (R : Type u)) : Spec (boundedPresRing T) ⟶ S :=
  Spec.map (CommRingCat.ofHom (algebraMap (R : Type u) (T.eval.obj : Type u))) ≫ ι₀

/-- The algebra of a presentation has at most `max ℵ₀ #R` elements. -/
theorem mk_boundedPresRing_le (T : FGAlgCatSkeleton (R : Type u)) :
    #(boundedPresRing T) ≤ max ℵ₀ #R :=
  (Cardinal.mk_le_of_surjective (f := Ideal.Quotient.mk T.I)
    Ideal.Quotient.mk_surjective).trans (Cardinal.mk_le_of_algebra_finiteType R _)

include ι₀ in
/-- The size of the spectrum of the algebra of a presentation is at most that of `S`. -/
theorem size_spec_boundedPresRing_le (T : FGAlgCatSkeleton (R : Type u)) :
    (Spec (boundedPresRing T)).size ≤ S.size := by
  refine le_trans ?_ (Scheme.size_le_of_isOpenImmersion ι₀)
  rw [Scheme.size_Spec, Scheme.size_Spec]
  exact max_le (le_max_left _ _) (mk_boundedPresRing_le T)

omit [IsOpenImmersion ι₀] in
/-- There are at most `2 ^ max ℵ₀ #R` presentations of finitely generated `R`-algebras. -/
theorem mk_fgAlgCatSkeleton_le' (R : CommRingCat.{u}) :
    #(FGAlgCatSkeleton (R : Type u)) ≤ 2 ^ max ℵ₀ #R := by
  have hpow : ℵ₀ ≤ (2 : Cardinal.{u}) ^ max ℵ₀ #R :=
    (le_max_left _ _).trans (Cardinal.cantor _).le
  have hinj : Function.Injective
      (fun A : FGAlgCatSkeleton (R : Type u) ↦ (⟨ULift.up A.n, A.I⟩ :
        Σ m : ULift.{u} ℕ, Ideal (MvPolynomial (Fin m.down) R))) := by
    rintro ⟨n, I⟩ ⟨n', I'⟩ h
    simp only [Sigma.mk.injEq, ULift.up.injEq] at h
    obtain ⟨rfl, h2⟩ := h
    simpa using h2
  calc #(FGAlgCatSkeleton (R : Type u))
      ≤ #(Σ m : ULift.{u} ℕ, Ideal (MvPolynomial (Fin m.down) R)) :=
        Cardinal.mk_le_of_injective hinj
    _ = Cardinal.sum (fun m : ULift.{u} ℕ ↦ #(Ideal (MvPolynomial (Fin m.down) R))) :=
        Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : ULift.{u} ℕ ↦ (2 : Cardinal.{u}) ^ max ℵ₀ #R) := by
        refine Cardinal.sum_le_sum _ _ (fun m ↦ ?_)
        calc #(Ideal (MvPolynomial (Fin m.down) R))
            ≤ #(Set (MvPolynomial (Fin m.down) R)) :=
              Cardinal.mk_le_of_injective SetLike.coe_injective
          _ = 2 ^ #(MvPolynomial (Fin m.down) R) := Cardinal.mk_set
          _ ≤ 2 ^ max ℵ₀ #R :=
              Cardinal.power_le_power_left two_ne_zero
                (Cardinal.mk_le_of_algebra_finiteType R _)
    _ = #(ULift.{u} ℕ) * (2 : Cardinal.{u}) ^ max ℵ₀ #R := Cardinal.sum_const' _ _
    _ ≤ 2 ^ max ℵ₀ #R := by
        rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
        exact (Cardinal.mul_le_max _ _).trans (by simp [hpow])

/-- There are at most `#B ^ #A` ring homomorphisms from `A` to `B`. -/
private theorem mk_commRingCat_hom_le (A B : CommRingCat.{u}) : #(A ⟶ B) ≤ #B ^ #A :=
  (Cardinal.mk_le_of_injective (f := fun φ x ↦ φ.hom x)
    (fun _ _ h ↦ CommRingCat.hom_ext (RingHom.ext (congrFun h)))).trans_eq
    (Cardinal.power_def _ _).symm

/-- The presentations of `R`-algebras `A` with a lift of the geometric point to `Spec A` such that
`Spec A ⟶ Spec R ⟶ S` is étale. -/
def EtaleNeighborhoodBoundedIndex : Type u :=
  {d : Σ T : FGAlgCatSkeleton (R : Type u), (s.source ⟶ Spec (boundedPresRing T)) //
    Etale (boundedPresMap ι₀ d.1) ∧ d.2 ≫ boundedPresMap ι₀ d.1 = s.hom}

/-- The étale neighbourhood `Spec A` of an element of the index set. -/
def etaleNeighborhoodBoundedStage (d : EtaleNeighborhoodBoundedIndex s ι₀) :
    (geometricPointFiber E S hS s).Elements :=
  have hc : E.Contains (Spec (boundedPresRing d.1.1)) :=
    (size_spec_boundedPresRing_le ι₀ d.1.1).trans_lt hS
  have := d.2.1
  (geometricPointFiber E S hS s).elementsMk
    ⟨Over.mk (ObjectProperty.homMk (boundedPresMap ι₀ d.1.1) :
      E.obj (Spec (boundedPresRing d.1.1)) hc ⟶ E.obj S hS),
    (inferInstanceAs (Etale (boundedPresMap ι₀ d.1.1)))⟩ ⟨d.1.2, d.2.2⟩

/-- The étale neighbourhoods of the family are affine. -/
instance isAffine_etaleNeighborhoodBoundedStage (d : EtaleNeighborhoodBoundedIndex s ι₀) :
    IsAffine ((etaleNeighborhoodDiagram E S hS s).obj
      (etaleNeighborhoodBoundedStage E hS s ι₀ d)) :=
  inferInstanceAs (IsAffine (Spec (boundedPresRing d.1.1)))

omit [IsOpenImmersion ι₀] in
/-- The index set has at most `2 ^ max ℵ₀ #R * #k ^ max ℵ₀ #R` elements, where `k` is the field of
the geometric point. -/
theorem mk_etaleNeighborhoodBoundedIndex_le :
    #(EtaleNeighborhoodBoundedIndex s ι₀) ≤
      2 ^ max ℵ₀ #R * #s.residueField ^ max ℵ₀ #R := by
  calc #(EtaleNeighborhoodBoundedIndex s ι₀)
      ≤ #(Σ T : FGAlgCatSkeleton (R : Type u), (s.source ⟶ Spec (boundedPresRing T))) :=
        Cardinal.mk_subtype_le _
    _ = Cardinal.sum (fun T : FGAlgCatSkeleton (R : Type u) ↦
          #(s.source ⟶ Spec (boundedPresRing T))) := Cardinal.mk_sigma _
    _ ≤ Cardinal.sum (fun _ : FGAlgCatSkeleton (R : Type u) ↦
          #s.residueField ^ max ℵ₀ #R) := by
        refine Cardinal.sum_le_sum _ _ (fun T ↦ ?_)
        calc #(s.source ⟶ Spec (boundedPresRing T))
            = #(boundedPresRing T ⟶ CommRingCat.of s.residueField) :=
              Cardinal.mk_congr Spec.homEquiv
          _ ≤ #s.residueField ^ #(boundedPresRing T) := mk_commRingCat_hom_le _ _
          _ ≤ #s.residueField ^ max ℵ₀ #R :=
              Cardinal.power_le_power_left (Cardinal.mk_ne_zero _) (mk_boundedPresRing_le T)
    _ = #(FGAlgCatSkeleton (R : Type u)) * #s.residueField ^ max ℵ₀ #R :=
        Cardinal.sum_const' _ _
    _ ≤ 2 ^ max ℵ₀ #R * #s.residueField ^ max ℵ₀ #R :=
        mul_le_mul' (mk_fgAlgCatSkeleton_le' R) le_rfl

/-- Every étale neighbourhood of the geometric point has a refinement in the family. -/
theorem etaleNeighborhoodBoundedIndex_weaklyInitial (s₀ : s.source ⟶ Spec R)
    (hs₀ : s₀ ≫ ι₀ = s.hom) (U : (geometricPointFiber E S hS s).Elements) :
    ∃ d : EtaleNeighborhoodBoundedIndex s ι₀,
      Nonempty (etaleNeighborhoodBoundedStage E hS s ι₀ d ⟶ U) := by
  let f : (SmallEtale.toScheme E S hS).obj U.1 ⟶ S := E.inclusion.map U.1.obj.hom
  have : Etale f := U.1.property
  obtain ⟨C, j, _, g, q, hg, hq, hqg⟩ :=
    Scheme.exists_affine_factorization ι₀ f U.2.1 s₀ (hs₀.trans U.2.2.symm)
  have : Etale (g ≫ ι₀) := hg ▸ inferInstance
  have : Etale g := Etale.of_comp g ι₀
  have hft : (Spec.preimage g).hom.FiniteType :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).1
      ((Spec.map_preimage g).symm ▸ inferInstance)
  obtain ⟨T, e, he⟩ := hft.exists_smallRepr
  let α : Spec (boundedPresRing T) ≅ Spec C :=
    Scheme.Spec.mapIso (RingEquiv.toCommRingCatIso e.symm).op
  have hα : α.hom ≫ g = Spec.map (CommRingCat.ofHom (algebraMap R (T.eval.obj : Type u))) := by
    refine (congrArg (α.hom ≫ ·) (Spec.map_preimage g).symm).trans ((Spec.map_comp _ _).symm.trans
      (congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun z ↦ ?_))))
    exact (congrArg e.symm (RingHom.congr_fun he z)).trans (e.symm_apply_apply _)
  have hmap : (α.hom ≫ j) ≫ f = boundedPresMap ι₀ T := by
    rw [Category.assoc, ← hg, ← Category.assoc, hα]
    exact rfl
  have hp : (q ≫ α.inv) ≫ α.hom ≫ j = U.2.1 := by
    rw [Category.assoc, Iso.inv_hom_id_assoc, hq]
  have hEt : Etale (boundedPresMap ι₀ T) := hmap ▸ inferInstance
  have hqS : (q ≫ α.inv) ≫ boundedPresMap ι₀ T = s.hom := by
    rw [← hmap, ← Category.assoc, hp]
    exact U.2.2
  exact ⟨⟨⟨T, q ≫ α.inv⟩, hEt, hqS⟩, ⟨etaleNeighborhoodHom E S hS s _ U (α.hom ≫ j) hmap hp⟩⟩

/-- The index set with the morphisms of étale neighbourhoods. -/
abbrev EtaleNeighborhoodBounded : Type u :=
  InducedCategory (geometricPointFiber E S hS s).Elements
    (etaleNeighborhoodBoundedStage E hS s ι₀)

/-- The functor from the index category to étale neighbourhoods. -/
abbrev etaleNeighborhoodBoundedFunctor :
    EtaleNeighborhoodBounded E hS s ι₀ ⥤ (geometricPointFiber E S hS s).Elements :=
  inducedFunctor (etaleNeighborhoodBoundedStage E hS s ι₀)

variable {s ι₀} (s₀ : s.source ⟶ Spec R) (hs₀ : s₀ ≫ ι₀ = s.hom)

include hs₀ in
/-- The index category is cofiltered. -/
theorem isCofiltered_etaleNeighborhoodBounded :
    IsCofiltered (EtaleNeighborhoodBounded E hS s ι₀) :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (etaleNeighborhoodBoundedFunctor E hS s ι₀)
    (etaleNeighborhoodBoundedIndex_weaklyInitial E hS s ι₀ s₀ hs₀)

include hs₀ in
/-- The functor from the index category to étale neighbourhoods is initial. -/
theorem initial_etaleNeighborhoodBoundedFunctor :
    (etaleNeighborhoodBoundedFunctor E hS s ι₀).Initial :=
  Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful
    (etaleNeighborhoodBoundedFunctor E hS s ι₀)
    (etaleNeighborhoodBoundedIndex_weaklyInitial E hS s ι₀ s₀ hs₀)

variable (s ι₀) in
/-- The strict henselization as a cone over the family. -/
def strictHenselizationBoundedCone :
    Cone (etaleNeighborhoodBoundedFunctor E hS s ι₀ ⋙ etaleNeighborhoodDiagram E S hS s) :=
  (strictHenselizationCone E S hS s).whisker (etaleNeighborhoodBoundedFunctor E hS s ι₀)

/-- The strict henselization is the limit of the family. -/
def strictHenselizationBoundedConeIsLimit :
    IsLimit (strictHenselizationBoundedCone E hS s ι₀) :=
  have := isCofiltered_etaleNeighborhoodBounded E hS s₀ hs₀
  have := initial_etaleNeighborhoodBoundedFunctor E hS s₀ hs₀
  (Functor.Initial.isLimitWhiskerEquiv (etaleNeighborhoodBoundedFunctor E hS s ι₀)
    (strictHenselizationCone E S hS s)).symm (strictHenselizationConeIsLimit E S hS s)

end AlgebraicGeometry
