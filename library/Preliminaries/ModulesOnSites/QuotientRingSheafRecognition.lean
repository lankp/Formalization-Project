/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/QuotientRingSheafRecognition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.QuotientRingSheafEpi

/-!
# Locally surjective morphisms of sheaves of rings are quotients

Let `α : O ⟶ R` be a morphism of sheaves of commutative rings on a site and `I` a sheaf of ideals of
`O`.

## Main definitions

* `DCAG.Sites.quotientRingSheafDesc`: the morphism `O/I ⟶ R` of a morphism `α` that vanishes on `I`.
* `DCAG.Sites.quotientRingSheafIso`: the isomorphism `O/I ≅ R` if `α` is locally surjective with
  kernel `I`.

## References

* [Stacks Project, Tag 0942](https://stacks.math.columbia.edu/tag/0942)
* [Stacks Project, Tag 01AG](https://stacks.math.columbia.edu/tag/01AG)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Sites

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C}
  [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})]
  {O R : Sheaf J CommRingCat.{u}} [HasWeakSheafify J CommRingCat.{u}]
  (α : O ⟶ R) (I : IdealSubsheaf O)

/-- The maps `O(V)/I(V) ⟶ R(V)` of a morphism `α` that vanishes on `I`. -/
def quotientPresheafDesc (hI : ∀ V : Cᵒᵖ, sectionIdeal I V ≤ RingHom.ker (α.hom.app V).hom) :
    quotientPresheaf I ⟶ R.obj where
  app V := CommRingCat.ofHom (Ideal.Quotient.lift (sectionIdeal I V) (α.hom.app V).hom (hI V))
  naturality {V W} f := by
    apply CommRingCat.hom_ext
    apply Ideal.Quotient.ringHom_ext
    ext a
    exact ConcreteCategory.congr_hom (α.hom.naturality f) a

/-- The morphism `O/I ⟶ R` of a morphism `α` that vanishes on `I`. -/
def quotientRingSheafDesc (hI : ∀ V : Cᵒᵖ, sectionIdeal I V ≤ RingHom.ker (α.hom.app V).hom) :
    quotientRingSheaf I ⟶ R :=
  ⟨sheafifyLift J (quotientPresheafDesc α I hI) R.property⟩

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The composite `O ⟶ O/I ⟶ R` is `α`. -/
@[reassoc (attr := simp)]
theorem toQuotientRingSheaf_comp_quotientRingSheafDesc
    (hI : ∀ V : Cᵒᵖ, sectionIdeal I V ≤ RingHom.ker (α.hom.app V).hom) :
    toQuotientRingSheaf I ≫ quotientRingSheafDesc α I hI = α := by
  apply Sheaf.hom_ext
  change (toQuotientPresheaf I ≫ toSheafify J (quotientPresheaf I)) ≫
    sheafifyLift J (quotientPresheafDesc α I hI) R.property = α.hom
  rw [Category.assoc, toSheafify_sheafifyLift]
  ext V a
  rfl

omit [J.HasSheafCompose (forget₂ CommRingCat.{u} RingCat.{u})] in
/-- The composite `O ⟶ O/I ⟶ R` is `α`, on sections. -/
theorem quotientRingSheafDesc_app_apply
    (hI : ∀ V : Cᵒᵖ, sectionIdeal I V ≤ RingHom.ker (α.hom.app V).hom) (V : Cᵒᵖ)
    (a : O.obj.obj V) :
    (quotientRingSheafDesc α I hI).hom.app V ((toQuotientRingSheaf I).hom.app V a) =
      α.hom.app V a :=
  ConcreteCategory.congr_hom
    (congrArg (fun g : O ⟶ R => g.hom.app V)
      (toQuotientRingSheaf_comp_quotientRingSheafDesc α I hI)) a

/-- If `α` is locally surjective, then so is `O/I ⟶ R`. -/
instance isLocallySurjective_quotientRingSheafDesc
    (hI : ∀ V : Cᵒᵖ, sectionIdeal I V ≤ RingHom.ker (α.hom.app V).hom)
    [Presheaf.IsLocallySurjective J α.hom] :
    Presheaf.IsLocallySurjective J (quotientRingSheafDesc α I hI).hom where
  imageSieve_mem {V} z := by
    refine J.superset_covering ?_ (Presheaf.imageSieve_mem J α.hom z)
    rintro W g ⟨a, ha⟩
    exact ⟨(toQuotientRingSheaf I).hom.app (op W) a,
      (quotientRingSheafDesc_app_apply α I hI (op W) a).trans ha⟩

/-- If the kernel of `α` is contained in `I`, then `O/I ⟶ R` is locally injective. -/
theorem isLocallyInjective_quotientRingSheafDesc
    (hI : ∀ V : Cᵒᵖ, sectionIdeal I V ≤ RingHom.ker (α.hom.app V).hom)
    (hI' : ∀ V : Cᵒᵖ, RingHom.ker (α.hom.app V).hom ≤ sectionIdeal I V) :
    Presheaf.IsLocallyInjective J (quotientRingSheafDesc α I hI).hom where
  equalizerSieve_mem {V} x y h := by
    have := isLocallySurjective_toQuotientRingSheaf I
    refine J.superset_covering ?_ (J.intersection_covering
      (Presheaf.imageSieve_mem J (toQuotientRingSheaf I).hom x)
      (Presheaf.imageSieve_mem J (toQuotientRingSheaf I).hom y))
    rintro W g ⟨⟨a, ha⟩, ⟨b, hb⟩⟩
    have key : ∀ (c : O.obj.obj (op W)) (z : (quotientRingSheaf I).obj.obj V),
        (toQuotientRingSheaf I).hom.app (op W) c = (quotientRingSheaf I).obj.map g.op z →
        α.hom.app (op W) c =
          R.obj.map g.op ((quotientRingSheafDesc α I hI).hom.app V z) := by
      intro c z hc
      rw [← quotientRingSheafDesc_app_apply α I hI (op W) c, hc]
      exact ConcreteCategory.congr_hom
        ((quotientRingSheafDesc α I hI).hom.naturality g.op) z
    have hab : a - b ∈ RingHom.ker (α.hom.app (op W)).hom := by
      rw [RingHom.mem_ker, map_sub, sub_eq_zero, key a x ha, key b y hb, h]
    change (quotientRingSheaf I).obj.map g.op x = (quotientRingSheaf I).obj.map g.op y
    rw [← ha, ← hb, ← sub_eq_zero, ← map_sub]
    exact app_mem_ker_of_mem I (op W) (hI' (op W) hab)

variable [Presheaf.IsLocallySurjective J α.hom]

/-- If `α` is locally surjective with kernel `I`, then `O/I ⟶ R` is an isomorphism. -/
theorem isIso_quotientRingSheafDesc
    (hI : ∀ V : Cᵒᵖ, RingHom.ker (α.hom.app V).hom = sectionIdeal I V) :
    IsIso (quotientRingSheafDesc α I fun V => (hI V).ge) :=
  have := isLocallyInjective_quotientRingSheafDesc α I (fun V => (hI V).ge) fun V => (hI V).le
  (Sheaf.isLocallyBijective_iff_isIso _).1 ⟨inferInstance, inferInstance⟩

/-- The isomorphism `O/I ≅ R` for a locally surjective morphism `α : O ⟶ R` with kernel `I`. -/
def quotientRingSheafIso (hI : ∀ V : Cᵒᵖ, RingHom.ker (α.hom.app V).hom = sectionIdeal I V) :
    quotientRingSheaf I ≅ R :=
  haveI := isIso_quotientRingSheafDesc α I hI
  asIso (quotientRingSheafDesc α I fun V => (hI V).ge)

/-- The isomorphism `quotientRingSheafIso` is given by `quotientRingSheafDesc`. -/
@[simp] theorem quotientRingSheafIso_hom
    (hI : ∀ V : Cᵒᵖ, RingHom.ker (α.hom.app V).hom = sectionIdeal I V) :
    (quotientRingSheafIso α I hI).hom = quotientRingSheafDesc α I fun V => (hI V).ge :=
  rfl

/-- The composite `O ⟶ O/I ≅ R` is `α`. -/
@[reassoc (attr := simp)]
theorem toQuotientRingSheaf_comp_quotientRingSheafIso_hom
    (hI : ∀ V : Cᵒᵖ, RingHom.ker (α.hom.app V).hom = sectionIdeal I V) :
    toQuotientRingSheaf I ≫ (quotientRingSheafIso α I hI).hom = α :=
  toQuotientRingSheaf_comp_quotientRingSheafDesc α I fun V => (hI V).ge

end DCAG.Sites

end
