/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/ReesComapLocallySurjective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ReesComapAlgebraSheaf

/-!
# Generation of the Rees algebra of an inverse image

Let `g : Z ⟶ Y` be a morphism of schemes with `Y` affine and `K` a quasi-coherent sheaf of ideals on
`Y`.  The homomorphism `ψ : g^* (⨁ₙ Kⁿ) ⟶ ⨁ₙ (K 𝒪_Z)ⁿ` is surjective on the sections over affine
opens, since `(K 𝒪_Z)ⁿ` is generated there by the inverse images of the global sections of `Kⁿ`.

## Main definitions

* `DCAG.Blowup.reesComapImage`: the image of `ψ` on the sections over an open.

## Main results

* `DCAG.Blowup.surjective_reesComapPullbackHom_right_app_of_isAffineOpen`: the surjectivity over
  affine opens.
* `DCAG.Blowup.isLocallySurjective_reesComapPullbackHom`: `ψ` is locally surjective.
* `isLocallySurjective_baseReesComapPullbackHom`: the case of an ideal of a ring `A` and a scheme
  over `Spec A`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01OG, 02O8, 0897
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open DCAG.Blowup DCAG.RelativeSpec DCAG.AffineAlgebraEquivalence
open DCAG.AlgebraicGeometry.GradedProperCohomology

universe u

namespace DCAG.Blowup

variable {Z Y : Scheme.{u}} (g : Z ⟶ Y) (K : Y.IdealSheafData) [IsAffine Y]

/-- The inverse image of a global section of `Kⁿ` as a section of `⨁ₙ (K 𝒪_Z)ⁿ`. -/
theorem reesComapSections_ungradedIncl (n : ℤ)
    (x : (reesPiece K n).val.obj (op (⊤ : Y.Opens))) :
    reesComapSections g K ((reesGradedAlgebra K).ungradedIncl n x) =
      (reesGradedAlgebra (K.comap g)).ungradedIncl n
        ((reesPieceComap g K n).val.app (op ⊤) x) := by
  have h : (DCAG.RelativeSpec.totalSectionsRingEquiv Y (reesGradedAlgebra K)
        (fun i j W a b ↦ reesMultiplication_comm K i j W a b)
        (isAffineOpen_top Y)).symm ((reesGradedAlgebra K).ungradedIncl n x) =
      (reesGradedAlgebra K).toPresheafGradedAlgebra.incl n x :=
    (DCAG.RelativeSpec.totalSectionsRingEquiv Y (reesGradedAlgebra K)
        (fun i j W a b ↦ reesMultiplication_comm K i j W a b)
        (isAffineOpen_top Y)).symm_apply_apply _
  exact (congrArg (reesComapTotalHom g K ⊤) h).trans (reesComapTotalHom_incl g K ⊤ n x)

/-- The image of `ψ` on the sections over an open, as a subring. -/
def reesComapImage (V : Z.Opens) :
    Subring ↥(AlgebraSheaf.sections (reesAlgebraSheaf (K.comap g)) V) :=
  RingHom.range ((reesComapPullbackHom g K).right.hom.app (op V)).hom

/-- The image of `ψ` contains the functions. -/
theorem mem_reesComapImage_structureMap (V : Z.Opens)
    (r : Z.ringCatSheaf.obj.obj (op V)) :
    ((reesGradedAlgebra (K.comap g)).ungradedStructureMap.hom.app (op V)).hom r ∈
      reesComapImage g K V := by
  refine ⟨ConcreteCategory.hom
      (((algebraPullback g).obj (reesAlgebraSheaf K)).hom.hom.app (op V)) r, ?_⟩
  exact congrArg (fun φ : Z.sheaf ⟶ (reesAlgebraSheaf (K.comap g)).right ↦
      ConcreteCategory.hom (φ.hom.app (op V)) r) (Under.w (reesComapPullbackHom g K))

/-- The image of `ψ` contains the inverse images of the global sections of `Kⁿ`. -/
theorem mem_reesComapImage_comap (n : ℤ) (x : (reesPiece K n).val.obj (op (⊤ : Y.Opens))) :
    (reesGradedAlgebra (K.comap g)).ungradedIncl n
        ((reesPieceComap g K n).val.app (op ⊤) x) ∈
      reesComapImage g K (g ⁻¹ᵁ (⊤ : Y.Opens)) :=
  ⟨_, (reesComapPullbackHom_app_unit g K ((reesGradedAlgebra K).ungradedIncl n x)).trans
    (reesComapSections_ungradedIncl g K n x)⟩

/-- The restriction of a section in the image of `ψ` lies in the image of `ψ`. -/
theorem mem_reesComapImage_of_le {V W : Z.Opens} (h : V ≤ W)
    {t : ↥(AlgebraSheaf.sections (reesAlgebraSheaf (K.comap g)) W)}
    (ht : t ∈ reesComapImage g K W) :
    ConcreteCategory.hom ((reesAlgebraSheaf (K.comap g)).right.obj.map (homOfLE h).op) t ∈
      reesComapImage g K V := by
  obtain ⟨u, hu⟩ := ht
  refine ⟨ConcreteCategory.hom
    (((algebraPullback g).obj (reesAlgebraSheaf K)).right.obj.map (homOfLE h).op) u, ?_⟩
  refine Eq.trans
    (NatTrans.naturality_apply (reesComapPullbackHom g K).right.hom (homOfLE h).op u) ?_
  exact congrArg (fun z ↦ ConcreteCategory.hom
    ((reesAlgebraSheaf (K.comap g)).right.obj.map (homOfLE h).op) z) hu

/-- The image of `ψ` over `V` contains the restrictions of the inverse images of the global sections
of `Kⁿ`. -/
theorem mem_reesComapImage_comap_restrict {V : Z.Opens} (hV : V ≤ g ⁻¹ᵁ (⊤ : Y.Opens)) (n : ℤ)
    (x : (reesPiece K n).val.obj (op (⊤ : Y.Opens))) :
    (reesGradedAlgebra (K.comap g)).ungradedIncl n
        (DCAG.sectionRestrict (reesPiece (K.comap g) n).val (homOfLE hV).op
          ((reesPieceComap g K n).val.app (op ⊤) x)) ∈
      reesComapImage g K V := by
  obtain ⟨u, hu⟩ := mem_reesComapImage_of_le g K hV (mem_reesComapImage_comap g K n x)
  exact ⟨u, hu.trans ((reesGradedAlgebra (K.comap g)).ungradedIncl_naturality
    (homOfLE hV).op n ((reesPieceComap g K n).val.app (op ⊤) x))⟩

omit [IsAffine Y] in
/-- The function underlying the restriction of the inverse image of a global section `x` of `Kⁿ` is
the inverse image of the function underlying `x`. -/
theorem reesPieceAmbient_comap_restrict {V : Z.Opens} (hV : V ≤ g ⁻¹ᵁ (⊤ : Y.Opens)) (n : ℤ)
    (x : (reesPiece K n).val.obj (op (⊤ : Y.Opens))) :
    reesPieceAmbient (K.comap g) n V
        (DCAG.sectionRestrict (reesPiece (K.comap g) n).val (homOfLE hV).op
          ((reesPieceComap g K n).val.app (op ⊤) x)) =
      (g.appLE (⊤ : Y.Opens) V hV).hom (reesPieceAmbient K n ⊤ x) :=
  (reesPieceAmbient_restrict (K.comap g) n V (g ⁻¹ᵁ (⊤ : Y.Opens)) hV _).trans
    (congrArg (ConcreteCategory.hom (Z.presheaf.map (homOfLE hV).op))
      (reesPieceAmbient_comap g K n ⊤ x))

/-- A section equal to one in the image of `ψ` lies in the image of `ψ`. -/
theorem mem_reesComapImage_congr {V : Z.Opens}
    {a b : (reesGradedAlgebra (K.comap g)).ungradedSheaf.obj.obj (op V)} (h : a = b)
    (ha : a ∈ reesComapImage g K V) : b ∈ reesComapImage g K V := h ▸ ha

/-- The zero section of `(K 𝒪_Z)ⁿ` lies in the image of `ψ`. -/
private theorem mem_reesComapImage_ungradedIncl_zero (n : ℤ) (V : Z.Opens) :
    (reesGradedAlgebra (K.comap g)).ungradedIncl n
      (0 : (reesPiece (K.comap g) n).val.obj (op V)) ∈ reesComapImage g K V :=
  mem_reesComapImage_congr g K
    (DCAG.GradedAlgebra.inclSheaf_zero
      (reesGradedAlgebra (K.comap g)).toPresheafGradedAlgebra _ n).symm
    (reesComapImage g K V).zero_mem

/-- For `n ≥ 0` every function on `V` in the ideal generated by the inverse image of `K(Y)ⁿ`
underlies a section of `(K 𝒪_Z)ⁿ` in the image of `ψ`. -/
theorem exists_mem_reesComapImage_of_mem_map (n : ℤ) (hn : 0 ≤ n) {V : Z.Opens}
    (hV : V ≤ g ⁻¹ᵁ (⊤ : Y.Opens)) {c : Γ(Z, V)}
    (hc : c ∈ Ideal.map (g.appLE (⊤ : Y.Opens) V hV).hom
      (K.ideal ⟨⊤, isAffineOpen_top Y⟩ ^ n.toNat)) :
    ∃ x' : (reesPiece (K.comap g) n).val.obj (op V),
      reesPieceAmbient (K.comap g) n V x' = c ∧
      (reesGradedAlgebra (K.comap g)).ungradedIncl n x' ∈ reesComapImage g K V := by
  refine Submodule.span_induction
    (p := fun c _ ↦ ∃ x' : (reesPiece (K.comap g) n).val.obj (op V),
      reesPieceAmbient (K.comap g) n V x' = c ∧
      (reesGradedAlgebra (K.comap g)).ungradedIncl n x' ∈ reesComapImage g K V) ?_ ?_ ?_ ?_ hc
  · rintro t ⟨a, ha, rfl⟩
    refine ⟨DCAG.sectionRestrict (reesPiece (K.comap g) n).val (homOfLE hV).op
        ((reesPieceComap g K n).val.app (op ⊤)
          ((reesPieceAffineEquiv K n hn ⟨⊤, isAffineOpen_top Y⟩).symm ⟨a, ha⟩)), ?_,
      mem_reesComapImage_comap_restrict g K hV n _⟩
    refine (reesPieceAmbient_comap_restrict g K hV n _).trans ?_
    refine congrArg (ConcreteCategory.hom (g.appLE (⊤ : Y.Opens) V hV)) ?_
    refine (reesPieceAffineEquiv_coe K n hn ⟨⊤, isAffineOpen_top Y⟩ _).symm.trans ?_
    exact congrArg (fun z : ↥(K.ideal ⟨⊤, isAffineOpen_top Y⟩ ^ n.toNat) ↦ (z : Γ(Y, ⊤)))
      ((reesPieceAffineEquiv K n hn ⟨⊤, isAffineOpen_top Y⟩).apply_symm_apply ⟨a, ha⟩)
  · exact ⟨0, reesPieceAmbient_zero (K.comap g) n V,
      mem_reesComapImage_ungradedIncl_zero g K n V⟩
  · rintro c₁ c₂ - - ⟨x₁, hx₁, hm₁⟩ ⟨x₂, hx₂, hm₂⟩
    refine ⟨x₁ + x₂, (reesPieceAmbient_add (K.comap g) n V x₁ x₂).trans
      (congrArg₂ (· + ·) hx₁ hx₂), ?_⟩
    exact mem_reesComapImage_congr g K
      ((reesGradedAlgebra (K.comap g)).ungradedIncl_add n (op V) x₁ x₂).symm
      ((reesComapImage g K V).add_mem hm₁ hm₂)
  · rintro a c₁ - ⟨x₁, hx₁, hm₁⟩
    refine ⟨(show Z.ringCatSheaf.obj.obj (op V) from a) • x₁, ?_, ?_⟩
    · exact (reesPieceAmbient_smul (K.comap g) n V _ x₁).trans
        (congrArg (fun t ↦ (a : Γ(Z, V)) * t) hx₁)
    · exact mem_reesComapImage_congr g K
        ((reesGradedAlgebra (K.comap g)).ungradedIncl_smul n (op V) _ x₁).symm
        ((reesComapImage g K V).mul_mem
          (mem_reesComapImage_structureMap g K V _) hm₁)

/-- Over an affine open the sections of `(K 𝒪_Z)ⁿ` lie in the image of `ψ`. -/
theorem mem_reesComapImage_ungradedIncl {V : Z.Opens} (hV : IsAffineOpen V) (n : ℤ)
    (x : (reesPiece (K.comap g) n).val.obj (op V)) :
    (reesGradedAlgebra (K.comap g)).ungradedIncl n x ∈ reesComapImage g K V := by
  rcases lt_or_ge n 0 with hn | hn
  · have hsub : Subsingleton ↥((reesPiece (K.comap g) n).val.obj (op V)) :=
      DCAG.subsingleton_of_isZero (reesPiece_negative_isZero (K.comap g) n hn) (op V)
    obtain rfl : x = 0 := Subsingleton.elim _ _
    exact mem_reesComapImage_ungradedIncl_zero g K n V
  · have hVtop : V ≤ g ⁻¹ᵁ (⊤ : Y.Opens) := le_top
    have heq : (K.comap g).ideal ⟨V, hV⟩ ^ n.toNat =
        Ideal.map (g.appLE (⊤ : Y.Opens) V hVtop).hom
          (K.ideal ⟨⊤, isAffineOpen_top Y⟩ ^ n.toNat) :=
      (congrArg (· ^ n.toNat)
          (DCAG.IdealSheaf.ideal_comap_appLE K g ⟨⊤, isAffineOpen_top Y⟩ ⟨V, hV⟩ hVtop)).trans
        (Ideal.map_pow _ _ _).symm
    obtain ⟨x', hx', hm'⟩ := exists_mem_reesComapImage_of_mem_map g K n hn hVtop
      (heq ▸ reesPieceAmbient_mem_affine (K.comap g) n hn ⟨V, hV⟩ x)
    exact mem_reesComapImage_congr g K
      (congrArg ((reesGradedAlgebra (K.comap g)).ungradedIncl n)
        (reesPieceAmbient_injective (K.comap g) n hn V hx')) hm'

/-- Over an affine open the finite sums of homogeneous sections lie in the image of `ψ`. -/
theorem mem_reesComapImage_totalUnit {V : Z.Opens} (hV : IsAffineOpen V)
    (a : (reesGradedAlgebra (K.comap g)).toPresheafGradedAlgebra.Total (op V)) :
    (reesGradedAlgebra (K.comap g)).toPresheafGradedAlgebra.totalUnit
        (Opens.grothendieckTopology (Z : TopCat)) (op V) a ∈ reesComapImage g K V := by
  induction a using (reesGradedAlgebra (K.comap g)).toPresheafGradedAlgebra.incl_induction with
  | zero => exact mem_reesComapImage_congr g K (map_zero _).symm (reesComapImage g K V).zero_mem
  | incl n x => exact mem_reesComapImage_ungradedIncl g K hV n x
  | add a a' ha ha' =>
      exact mem_reesComapImage_congr g K (map_add _ a a').symm
        ((reesComapImage g K V).add_mem ha ha')

/-- The homomorphism `ψ` is surjective on the sections over an affine open. -/
theorem surjective_reesComapPullbackHom_right_app_of_isAffineOpen {V : Z.Opens}
    (hV : IsAffineOpen V) :
    Function.Surjective
      (ConcreteCategory.hom ((reesComapPullbackHom g K).right.hom.app (op V))) := by
  intro s
  refine RingHom.mem_range.mp ?_
  refine Eq.mp (congrArg (fun z ↦ z ∈ reesComapImage g K V) ?_)
    (mem_reesComapImage_totalUnit g K hV
      ((DCAG.RelativeSpec.totalSectionsRingEquiv Z (reesGradedAlgebra (K.comap g))
        (fun i j W a b ↦ reesMultiplication_comm (K.comap g) i j W a b) hV).symm s))
  exact (DCAG.RelativeSpec.totalSectionsRingEquiv Z (reesGradedAlgebra (K.comap g))
    (fun i j W a b ↦ reesMultiplication_comm (K.comap g) i j W a b) hV).apply_symm_apply s

/-- The homomorphism `ψ : g^* (⨁ₙ Kⁿ) ⟶ ⨁ₙ (K 𝒪_Z)ⁿ` is locally surjective. -/
theorem isLocallySurjective_reesComapPullbackHom :
    CategoryTheory.Sheaf.IsLocallySurjective (reesComapPullbackHom g K).right := by
  refine ⟨fun {W} s ↦ ?_⟩
  refine (Opens.grothendieckTopology (Z : TopCat)).superset_covering
      ((Sieve.generate_le_iff _ _).2 ?_) (generate_affineOpensPresieve_mem Z W)
  intro V i hV
  exact surjective_reesComapPullbackHom_right_app_of_isAffineOpen g K hV
    (ConcreteCategory.hom ((reesAlgebraSheaf (K.comap g)).right.obj.map i.op) s)

/-- The same statement for a sheaf of ideals that is equal to `K 𝒪_Z`. -/
theorem isLocallySurjective_reesComapPullbackHomOfEq {L : Z.IdealSheafData} (h : L = K.comap g) :
    CategoryTheory.Sheaf.IsLocallySurjective
      (h ▸ reesComapPullbackHom g K :
        (algebraPullback g).obj (reesAlgebraSheaf K) ⟶ reesAlgebraSheaf L).right := by
  subst h
  exact isLocallySurjective_reesComapPullbackHom g K

end DCAG.Blowup

namespace DCAG.Cohomology.FormalFunctions

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-- For an ideal `I` of `A` and `f : X ⟶ Spec A` the homomorphism `f^* (⨁ₙ Ĩⁿ) ⟶ ⨁ₙ (I 𝒪_X)ⁿ` is
locally surjective. -/
theorem isLocallySurjective_baseReesComapPullbackHom :
    CategoryTheory.Sheaf.IsLocallySurjective (baseReesComapPullbackHom I X).right :=
  DCAG.Blowup.isLocallySurjective_reesComapPullbackHomOfEq X.hom (specIdealSheaf I)
    (baseIdealSheaf_eq_comap_specIdealSheaf I X)

end DCAG.Cohomology.FormalFunctions
