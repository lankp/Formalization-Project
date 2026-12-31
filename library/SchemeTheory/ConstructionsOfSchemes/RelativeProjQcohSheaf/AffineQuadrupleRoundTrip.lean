/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/AffineQuadrupleRoundTrip.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTripleClassifyingMorphism
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineTripleQuadruple

/-!
# The classifying morphism of a quadruple over an affine base

Let `S` be affine, `𝒜` a graded `𝒪_S`-algebra with quasi-coherent pieces, `A` its graded
ring of global sections and `U_d` the union of the opens `D₊(f)` of `Proj A` with `f` of degree
`d`.  A quadruple over `T` induces a graded map from `A^{(d)}` to the ring of sections of its
invertible module, and so a morphism `T ⟶ U_d`.  This morphism depends only on the strict
equivalence class of the quadruple.  The structure morphism `T ⟶ S` is recovered from the graded
map.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.comparisonFamily`: the isomorphisms of tensor powers
  given by an isomorphism of Laurent algebras.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.classifyingHom`: the classifying morphism
  of a quadruple.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.classifyingHomOfClass`: the map from
  `F_d(T)` to the morphisms `T ⟶ U_d`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.AffineTripleSections.structureHom_veroneseSections`:
  the structure morphism is recovered.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Quadruple.classifyingHom_eq_of_strictlyEquivalent`:
  strictly equivalent quadruples have the same classifying morphism.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01NS](https://stacks.math.columbia.edu/tag/01NS)
* [Stacks Project, Tag 01NN](https://stacks.math.columbia.edu/tag/01NN)
* [Stacks Project, Tag 01I1](https://stacks.math.columbia.edu/tag/01I1)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open DCAG.RingedSpace
open DCAG.AlgebraicGeometry.CoherentMulSections (powCompare powCompare_hom_app_inv_app)
open DCAG.AlgebraicGeometry.MorphismToProjUniversal (psiSection unitorPow)
open DCAG.AlgebraicGeometry.ProjTripleStructureMorphism (unitGlobal divUnit zeroVeronese
  degreeZeroHom divUnit_eq_of_smul)
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.NonvanishingOpen (nonvanishingOpen)

universe u

universe v w

namespace DCAG.SheafOfModules.Invertible

open MonoidalCategory

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafOfModules.monoidalCategory DCAG.SheafOfModules.braidedCategory

/-- The counit of the adjunction `sheafificationForgetAdjunction` is that of
`sheafificationAdjunction`. -/
private lemma sheafificationForgetAdjunction_counit_app
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} (R : Sheaf J CommRingCat.{w})
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
    (M : _root_.SheafOfModules.{w} (DCAG.SheafOfModules.Tensor.ringSheaf R)) :
    (DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction R).counit.app M =
      (DCAG.SheafOfModules.Tensor.sheafificationAdjunction R).counit.app M := by
  rw [← Adjunction.homEquiv_symm_id, DCAG.SheafOfModules.Tensor.sheafificationForgetAdjunction,
    Adjunction.homEquiv_ofNatIsoRight_symm_apply, Category.id_comp, Adjunction.homEquiv_counit]
  exact (congrArg (· ≫ (DCAG.SheafOfModules.Tensor.sheafificationAdjunction R).counit.app M)
    ((DCAG.SheafOfModules.Tensor.sheafification R).map_id
      ((_root_.SheafOfModules.forget _).obj M))).trans (Category.id_comp _)

/-- In degree one, the comparison of the iterated tensor power with the integral tensor power,
followed by `L^{⊗ 1} ≅ L`, is the left unitor of `L`. -/
private theorem natTensorPowCompare_one_comp_tensorPowerOneIso
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (O : Cᵒᵖ ⥤ CommRingCat.{w})
    (hO : Presheaf.IsSheaf J
      (ringPresheaf O))
    [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
    (L : _root_.SheafOfModules.{w}
      (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO))
    [DCAG.SheafOfModules.IsInvertible O hO L] :
    (natTensorPowCompare O hO L 1).hom ≫
        (DCAG.SheafOfModules.TensorPower.tensorPowerOneIso O hO L).hom = (λ_ L).hom := by
  have h1 : (natTensorPowCompare O hO L 1).hom
      = (DCAG.SheafOfModules.tensorObjIso O hO
          (_root_.SheafOfModules.unit
            (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) L).hom := by
    change 𝟙 _ ≫ (𝟙 (tensorPow L 0) ⊗ₘ 𝟙 L) ≫
        ((DCAG.SheafOfModules.tensorObjIso O hO
          (_root_.SheafOfModules.unit
            (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) L).hom ≫ 𝟙 _) = _
    let comparison := (DCAG.SheafOfModules.tensorObjIso O hO
      (_root_.SheafOfModules.unit
        (DCAG.SheafOfModules.TensorSheafification.structureSheaf O hO)) L).hom
    exact (Category.id_comp _).trans
      ((congrArg (fun morphism ↦ morphism ≫ (comparison ≫ 𝟙 _))
        (MonoidalCategory.id_tensorHom_id (tensorPow L 0) L)).trans
          ((Category.id_comp _).trans (Category.comp_id comparison)))
  have h2 : (DCAG.SheafOfModules.TensorPower.tensorPowerOneIso O hO L).hom
      = (DCAG.SheafOfModules.tensorSheafLeftUnitor O hO L).hom :=
    congrArg (_ ≫ ·) (sheafificationForgetAdjunction_counit_app
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩ L)
  rw [h1, h2]
  exact (DCAG.SheafOfModules.leftUnitor_hom_eq O hO L).symm

end DCAG.SheafOfModules.Invertible

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

attribute [local instance] DCAG.Algebraization.sectionsModuleΓ
  DCAG.Algebraization.sectionsModuleΓSheaf DCAG.Algebraization.sectionsSMulCommClassΓ
  DCAG.Algebraization.sectionsModuleΓPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafPresheaf
  DCAG.Algebraization.sectionsModuleΓSheafVal

variable {T S : Scheme.{u}} {f : T ⟶ S}
  {A : SheafOfModules.GradedAlgebra.{u, u} (structureRingSheaf S.toRingedSpace)} {d : ℤ}
  {L : SheafOfModules.{u} (structureRingSheaf T.toRingedSpace)}
  [DCAG.SheafOfModules.IsInvertible T.toRingedSpace.presheaf (isSheafStruct T) L]

namespace Twisting

/-- The map that `ψ` induces on sections is semilinear. -/
theorem sectionHom_smul (ψ : Twisting f A d L) (k : ℤ)
    (U : (Opens S.toRingedSpace.carrier)ᵒᵖ)
    (r : (structureRingSheaf S.toRingedSpace).obj.obj U)
    (a : (A.piece (k * d)).val.obj U) :
    ψ.sectionHom k U (r • a) = sharp (ringedSpaceHom f) U r • ψ.sectionHom k U a := by
  change (ψ.app k).val.app _
      (pullbackUnit (ringedSpaceHom f) (A.piece (k * d)) U (r • a)) = _
  rw [pullbackUnit_smul]
  exact map_smul _ _ _

/-- The map that `ψ` induces on global sections is the map on sections over `S`. -/
theorem globalSectionHom_eq_sectionHom (ψ : Twisting f A d L) (k : ℤ)
    (a : (A.piece (k * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier))) :
    ψ.globalSectionHom k a = ψ.sectionHom k (op (⊤ : Opens S.toRingedSpace.carrier)) a :=
  AffineTripleSections.restrict_preimage_top f k _

/-- The map that `ψ` induces on global sections is semilinear.  The image `s` of the function `r` is
given by a hypothesis. -/
theorem globalSectionHom_smul (ψ : Twisting f A d L) (k : ℤ)
    (r : (structureRingSheaf S.toRingedSpace).obj.obj (op (⊤ : Opens S.toRingedSpace.carrier)))
    (s : (structureRingSheaf T.toRingedSpace).obj.obj (op (⊤ : Opens T.toRingedSpace.carrier)))
    (hs : s = sharp (ringedSpaceHom f) (op ⊤) r)
    (a : (A.piece (k * d)).val.obj (op (⊤ : Opens S.toRingedSpace.carrier))) :
    ψ.globalSectionHom k (r • a) = s • ψ.globalSectionHom k a := by
  subst hs
  exact (globalSectionHom_eq_sectionHom ψ k (r • a)).trans
    ((sectionHom_smul ψ k (op ⊤) r a).trans
      (congrArg (fun z ↦ sharp (ringedSpaceHom f) (op ⊤) r • z)
        (globalSectionHom_eq_sectionHom ψ k a).symm))

/-- The graded map `ψ` over `g`, as a graded map over a morphism `g'` equal to `g`. -/
def congrBase {g g' : T ⟶ S} (h : g = g') (ψ : Twisting g A d L) : Twisting g' A d L := h ▸ ψ

/-- The graded map `congrBase h ψ` is `ψ`. -/
theorem heq_congrBase {g g' : T ⟶ S} (h : g = g') (ψ : Twisting g A d L) :
    HEq (congrBase h ψ) ψ := by
  subst h
  rfl

end Twisting

namespace Quadruple

/-- A quadruple over `g`, as a quadruple over a morphism `g'` equal to `g`. -/
def congrBase {g g' : T ⟶ S} (h : g = g') (P : Quadruple g A d) : Quadruple g' A d := h ▸ P

/-- Two quadruples over equal morphisms are equal if their modules and their graded maps are. -/
theorem congrBase_eq {g g' : T ⟶ S} (h : g = g') (Q : Quadruple g A d) (P : Quadruple g' A d)
    (hL : Q.L = P.L) (hψ : HEq Q.twisting P.twisting) : congrBase h Q = P := by
  subst h
  change Q = P
  obtain ⟨L₁, i₁, t₁, e₁⟩ := Q
  obtain ⟨L₂, i₂, t₂, e₂⟩ := P
  cases hL
  cases hψ
  rfl

end Quadruple

section Veronese

variable {B : SheafGradedAlgebra S} {k : ℕ} {M : T.Modules}
  [DCAG.Ample.IsInvertibleModule T M]

/-- The graded map induced by `ψ` is semilinear. -/
theorem veroneseRaw_smul (ψ : Twisting f (situationAlgebra B) (k : ℤ) M) (n : ℕ)
    (r : Γ(S, ⊤)) (y : B.sectionPieces ⊤ (n * k)) :
    veroneseRaw ψ n (r • y) = f.appTop r • veroneseRaw ψ n y :=
  (congrArg ((powCompare M n).inv.app ⊤)
      (Twisting.globalSectionHom_smul ψ (n : ℤ) r (f.appTop r) rfl y)).trans
    (Scheme.Modules.Hom.app_smul (powCompare M n).inv _ _)

/-- In degree `0`, the graded map induced by `ψ` sends a function `r` on `S` to its pullback times
the unit section. -/
private theorem veroneseSections_toFun_zero_gradeZeroHom
    (ψ : Twisting f (situationAlgebra B) (k : ℤ) M) (hone : ∀ a : B.grading (⊤ : S.Opens) (0 * k),
      (a : B.sectionRing ⊤) = 1 → (veroneseSections ψ).toFun 0 a = unitGlobal M)
    (r : Γ(S, ⊤)) :
    (veroneseSections ψ).toFun 0
        (zeroVeronese (B.grading (⊤ : S.Opens)) k (B.gradeZeroHom ⊤ r))
      = f.appTop r • unitGlobal M := by
  set aOne : B.grading (⊤ : S.Opens) (0 * k) :=
    zeroVeronese (B.grading (⊤ : S.Opens)) k 1 with haOne
  set aR : B.grading (⊤ : S.Opens) (0 * k) :=
    zeroVeronese (B.grading (⊤ : S.Opens)) k (B.gradeZeroHom ⊤ r) with haR
  have hof : ∀ (a : B.grading (⊤ : S.Opens) (0 * k)) (c : B.sectionRing ⊤),
      (a : B.sectionRing ⊤) = c → DirectSum.of (B.sectionPieces ⊤) (0 * k)
        ((a : B.sectionRing ⊤) (0 * k)) = c :=
    fun a _ h ↦ (B.of_component ⊤ a).trans h
  have hyOne := hof aOne 1 rfl
  have hwR := hof aR (B.strHom ⊤ r) rfl
  have hsmul : DirectSum.of (B.sectionPieces ⊤) (0 * k)
      (r • (aOne : B.sectionRing ⊤) (0 * k))
      = DirectSum.of (B.sectionPieces ⊤) (0 * k) ((aR : B.sectionRing ⊤) (0 * k)) := by
    rw [← B.strHom_mul_of ⊤ r, hyOne, hwR, mul_one]
  have heq : (aR : B.sectionRing ⊤) (0 * k) = r • (aOne : B.sectionRing ⊤) (0 * k) := by
    have h := congrArg (fun u : B.sectionRing ⊤ ↦ u (0 * k)) hsmul
    simpa using h.symm
  have hfinal : veroneseRaw ψ 0 ((aR : B.sectionRing ⊤) (0 * k))
      = f.appTop r • veroneseRaw ψ 0 ((aOne : B.sectionRing ⊤) (0 * k)) :=
    (congrArg (veroneseRaw ψ 0) heq).trans
      (veroneseRaw_smul ψ 0 r ((aOne : B.sectionRing ⊤) (0 * k)))
  exact hfinal.trans (congrArg (fun z ↦ f.appTop r • z) (hone aOne rfl))

/-- The ring map in degree `0` of the graded map induced by `ψ` is the pullback of functions. -/
theorem degreeZeroHom_veroneseSections (ψ : Twisting f (situationAlgebra B) (k : ℤ) M)
    (hone : ∀ a : B.grading (⊤ : S.Opens) (0 * k),
      (a : B.sectionRing ⊤) = 1 → (veroneseSections ψ).toFun 0 a = unitGlobal M)
    (r : Γ(S, ⊤)) :
    degreeZeroHom (B.grading (⊤ : S.Opens)) (veroneseSections ψ) hone (B.gradeZeroHom ⊤ r)
      = f.appTop r :=
  divUnit_eq_of_smul ((veroneseSections_toFun_zero_gradeZeroHom ψ hone r).trans
    (congrArg (fun z ↦ f.appTop r • z)
      (DCAG.SectionRingProjMorphism.ToSpecZero.resTop_top (unitGlobal M)).symm))

/-- For an affine base, the morphism `T ⟶ S` recovered from the graded map induced by `ψ` is the
structure morphism. -/
theorem AffineTripleSections.structureHom_veroneseSections [IsAffine S]
    (ψ : Twisting f (situationAlgebra B) (k : ℤ) M)
    (hgen : (⨆ g : B.grading (⊤ : S.Opens) k,
      nonvanishingOpen T M (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections ψ) g)) = ⊤) :
    AffineTripleSections.structureHom B (veroneseSections ψ) hgen = f := by
  refine (DCAG.RelativeSpec.affineHomEquiv S T).injective ?_
  change (AffineTripleSections.structureHom B (veroneseSections ψ) hgen).appTop = f.appTop
  rw [AffineTripleSections.structureHom_appTop]
  refine CommRingCat.hom_ext (RingHom.ext fun r ↦ ?_)
  change degreeZeroHom (B.grading (⊤ : S.Opens)) (veroneseSections ψ)
      (AffineTripleSections.toFun_zero_eq_unitGlobal B (veroneseSections ψ) hgen)
      (B.gradeZeroHom ⊤ r) = f.appTop r
  exact degreeZeroHom_veroneseSections ψ
    (AffineTripleSections.toFun_zero_eq_unitGlobal B (veroneseSections ψ) hgen) r

end Veronese

section Quadruple

variable {B : SheafGradedAlgebra S} {k : ℕ}

/-- If a homomorphism `γ` of Laurent algebras carries `ψ` to `ψ'`, it does so on global sections. -/
theorem Twisting.app_globalSectionHom {M N : T.Modules}
    [DCAG.Ample.IsInvertibleModule T M] [DCAG.Ample.IsInvertibleModule T N]
    (ψ : Twisting f (situationAlgebra B) (k : ℤ) M)
    (ψ' : Twisting f (situationAlgebra B) (k : ℤ) N)
    (γ : laurent M ⟶ laurent N) (hψ : ∀ n : ℤ, ψ.app n ≫ γ.app n = ψ'.app n) (n : ℤ)
    (y : ((situationAlgebra B).piece (n * (k : ℤ))).val.obj
      (op (⊤ : Opens S.toRingedSpace.carrier))) :
    (γ.app n).val.app (op (⊤ : Opens T.toRingedSpace.carrier)) (ψ.globalSectionHom n y)
      = ψ'.globalSectionHom n y := by
  refine (congrArg ((γ.app n).val.app (op (⊤ : Opens T.toRingedSpace.carrier)))
      (Twisting.globalSectionHom_eq_sectionHom ψ n y)).trans ?_
  refine Eq.trans ?_ (Twisting.globalSectionHom_eq_sectionHom ψ' n y).symm
  exact (SheafOfModules.comp_val_app_apply (ψ.app n) (γ.app n) _ _).symm.trans
    (congrArg (fun θ : (pullbackFunctor (ringedSpaceHom f)).obj
        ((situationAlgebra B).piece (n * (k : ℤ))) ⟶ (laurent N).piece n ↦
      θ.val.app _ (pullbackUnit (ringedSpaceHom f)
        ((situationAlgebra B).piece (n * (k : ℤ))) (op ⊤) y)) (hψ n))

/-- The isomorphism of iterated tensor powers given by an isomorphism `γ` of Laurent algebras. -/
def comparisonFamily {M N : T.Modules}
    [DCAG.Ample.IsInvertibleModule T M] [DCAG.Ample.IsInvertibleModule T N]
    (γ : laurent M ≅ laurent N) (n : ℕ) :
    tensorPow M n ≅ tensorPow N n :=
  powCompare M n ≪≫
    { hom := γ.hom.app (n : ℤ)
      inv := γ.inv.app (n : ℤ)
      hom_inv_id := congrArg (fun φ : laurent M ⟶ laurent M ↦ φ.app (n : ℤ)) γ.hom_inv_id
      inv_hom_id := congrArg (fun φ : laurent N ⟶ laurent N ↦ φ.app (n : ℤ)) γ.inv_hom_id } ≪≫
    (powCompare N n).symm

/-- The value of `comparisonFamily γ n` on a global section. -/
theorem comparisonFamily_hom_app {M N : T.Modules}
    [DCAG.Ample.IsInvertibleModule T M] [DCAG.Ample.IsInvertibleModule T N]
    (γ : laurent M ≅ laurent N) (n : ℕ) (z : Γ(tensorPow M n, ⊤)) :
    (comparisonFamily γ n).hom.app ⊤ z
      = (powCompare N n).inv.app ⊤ ((γ.hom.app (n : ℤ)).val.app
          (op (⊤ : Opens T.toRingedSpace.carrier)) ((powCompare M n).hom.app ⊤ z)) := rfl

/-- If `γ` carries `ψ` to `ψ'`, then `comparisonFamily γ` carries the graded map induced by `ψ` to
that induced by `ψ'`. -/
theorem comparisonFamily_toFun {M N : T.Modules}
    [DCAG.Ample.IsInvertibleModule T M] [DCAG.Ample.IsInvertibleModule T N]
    (ψ : Twisting f (situationAlgebra B) (k : ℤ) M)
    (ψ' : Twisting f (situationAlgebra B) (k : ℤ) N)
    (γ : laurent M ≅ laurent N) (hψ : ∀ n : ℤ, ψ.app n ≫ γ.hom.app n = ψ'.app n) (n : ℕ)
    (x : B.grading (⊤ : S.Opens) (n * k)) :
    (comparisonFamily γ n).hom.app ⊤ ((veroneseSections ψ).toFun n x)
      = (veroneseSections ψ').toFun n x :=
  (congrArg ((powCompare N n).inv.app ⊤)
      (congrArg ((γ.hom.app (n : ℤ)).val.app (op ⊤))
        (powCompare_hom_app_inv_app M n
          (ψ.globalSectionHom (n : ℤ) ((x : B.sectionRing ⊤) (n * k)))))).trans
    (congrArg ((powCompare N n).inv.app ⊤)
      (Twisting.app_globalSectionHom ψ ψ' γ.hom hψ (n : ℤ)
        ((x : B.sectionRing ⊤) (n * k))))

section Rearrangement

/-- If `c ≫ o = w₂ ≫ lA` and `w₁ ≫ w₂` is the identity, then `(w₁ ≫ c) ≫ o` is `lA`. -/
private theorem comp_comp_of_retraction {D : Type*} [Category D] {A₀ B₀ P₀ N₀ : D}
    {w₁ : A₀ ⟶ B₀} {c : B₀ ⟶ P₀} {o : P₀ ⟶ N₀} {w₂ : B₀ ⟶ A₀} {lA : A₀ ⟶ N₀} {lB : B₀ ⟶ N₀}
    (h2 : c ≫ o = lB) (h3 : lB = w₂ ≫ lA) (hw : w₁ ≫ w₂ = 𝟙 A₀) :
    (w₁ ≫ c) ≫ o = lA := by
  rw [Category.assoc, h2, h3, ← Category.assoc, hw, Category.id_comp]

variable {Y : Scheme.{u}}

/-- The value of a composite of morphisms of modules on a section. -/
private theorem hom_app_comp_apply {A₀ B₀ C₀ : Y.Modules} (p : A₀ ⟶ B₀) (q : B₀ ⟶ C₀)
    (U : Y.Opens) (x : Γ(A₀, U)) : (p ≫ q).app U x = q.app U (p.app U x) := by
  rw [Scheme.Modules.Hom.comp_app]
  exact CategoryTheory.comp_apply _ _ x

/-- If `p = q ≫ r ≫ e⁻¹`, then `e ∘ p = r ∘ q` on sections. -/
theorem val_app_of_eq_comp_inv {A₀ B₀ C₀ D₀ : Y.Modules}
    (p : A₀ ⟶ D₀) (q : A₀ ⟶ B₀) (r : B₀ ⟶ C₀) (e : D₀ ≅ C₀) (U : Y.Opens) (x : Γ(A₀, U))
    (h : p = q ≫ r ≫ e.inv) :
    e.hom.app U (p.val.app (op U) x) = r.app U (q.app U x) := by
  have hx : p.val.app (op U) x = p.app U x := rfl
  subst h
  rw [hx, hom_app_comp_apply, hom_app_comp_apply, ← hom_app_comp_apply e.inv e.hom,
    e.inv_hom_id, Scheme.Modules.Hom.id_app, CategoryTheory.id_apply]

end Rearrangement

/-- In degree one, the comparison of the iterated with the integral tensor power, followed by
`L^{⊗ 1} ≅ L`, is the unitor. -/
theorem powCompare_one_comp_onePowIso (M : T.Modules)
    [DCAG.Ample.IsInvertibleModule T M] :
    (powCompare M 1).hom ≫ (onePowIso M).hom = (unitorPow M).hom := by
  let : (((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, _, u, u}
      ⟨T.presheaf, Presheaf.isSheaf_of_isSheaf_comp _ (T.presheaf) (forget₂ CommRingCat RingCat)
        ((CoherentMulSections.hStruct T))⟩).flip.obj (M))).IsEquivalence :=
    DCAG.SheafOfModules.isEquivalence_tensorRightFunctor_of_isInvertible
      T.presheaf (CoherentMulSections.hStruct T) M
  have h2 := DCAG.SheafOfModules.Invertible.natTensorPowCompare_one_comp_tensorPowerOneIso
    T.presheaf (CoherentMulSections.hStruct T) M
  have h3 := AlgebraicGeometry.leftUnitor_sheafOfModulesMonoidal_hom
    T.presheaf (CoherentMulSections.hStruct T) M
  have hw := (MonoidalCategory.whiskerRightIso
    (AlgebraicGeometry.SheafOfModules.unitIso T.presheaf
      (CoherentMulSections.hStruct T)) M).hom_inv_id
  exact comp_comp_of_retraction h2 h3 hw

/-- The form of `powCompare_one_comp_onePowIso` on global sections. -/
theorem onePowIso_hom_app_powCompare_one (M : T.Modules)
    [DCAG.Ample.IsInvertibleModule T M] (y : Γ(tensorPow M 1, ⊤)) :
    (onePowIso M).hom.app ⊤ ((powCompare M 1).hom.app ⊤ y) = (unitorPow M).hom.app ⊤ y :=
  (hom_app_comp_apply (powCompare M 1).hom (onePowIso M).hom ⊤ y).symm.trans
    (congrArg (fun φ : tensorPow M 1 ⟶ M ↦ φ.app ⊤ y)
      (powCompare_one_comp_onePowIso M))

/-- If the component of degree one of `γ` is `β`, then `comparisonFamily γ 1` is `β`, up to the
unitors. -/
theorem unitorPow_comparisonFamily_one {M N : T.Modules}
    [DCAG.Ample.IsInvertibleModule T M] [DCAG.Ample.IsInvertibleModule T N]
    (β : M ≅ N) (γ : laurent M ≅ laurent N)
    (hβ : ∀ u : Γ(onePowModule M, ⊤),
      (onePowIso N).hom.app ⊤ ((γ.hom.app 1).val.app
          (op (⊤ : Opens T.toRingedSpace.carrier)) u)
        = β.hom.app ⊤ ((onePowIso M).hom.app ⊤ u))
    (y : Γ(tensorPow M 1, ⊤)) :
    (unitorPow N).hom.app ⊤ ((comparisonFamily γ 1).hom.app ⊤ y)
      = β.hom.app ⊤ ((unitorPow M).hom.app ⊤ y) :=
  calc (unitorPow N).hom.app ⊤ ((comparisonFamily γ 1).hom.app ⊤ y)
      = (unitorPow N).hom.app ⊤ ((powCompare N 1).inv.app ⊤
          ((γ.hom.app 1).val.app (op (⊤ : Opens T.toRingedSpace.carrier))
            ((powCompare M 1).hom.app ⊤ y))) :=
        congrArg (fun z ↦ (unitorPow N).hom.app ⊤ z) (comparisonFamily_hom_app γ 1 y)
    _ = (onePowIso N).hom.app ⊤ ((powCompare N 1).hom.app ⊤ ((powCompare N 1).inv.app ⊤
          ((γ.hom.app 1).val.app (op (⊤ : Opens T.toRingedSpace.carrier))
            ((powCompare M 1).hom.app ⊤ y)))) := (onePowIso_hom_app_powCompare_one N _).symm
    _ = (onePowIso N).hom.app ⊤ ((γ.hom.app 1).val.app
          (op (⊤ : Opens T.toRingedSpace.carrier)) ((powCompare M 1).hom.app ⊤ y)) :=
        congrArg (fun z ↦ (onePowIso N).hom.app ⊤ z) (powCompare_hom_app_inv_app N 1 _)
    _ = β.hom.app ⊤ ((onePowIso M).hom.app ⊤ ((powCompare M 1).hom.app ⊤ y)) := hβ _
    _ = β.hom.app ⊤ ((unitorPow M).hom.app ⊤ y) :=
        congrArg (fun z ↦ β.hom.app ⊤ z) (onePowIso_hom_app_powCompare_one M y)

/-- Strictly equivalent quadruples have the same classifying morphism. -/
theorem Quadruple.classifyingHom_eq_of_strictlyEquivalent (hk : 0 < k)
    (P Q : Quadruple f (situationAlgebra B) (k : ℤ))
    (hPQ : Quadruple.StrictlyEquivalent P Q)
    (hgenP : (⨆ g : B.grading (⊤ : S.Opens) k, nonvanishingOpen T P.L
      (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections P.twisting) g)) = ⊤)
    (hgenQ : (⨆ g : B.grading (⊤ : S.Opens) k, nonvanishingOpen T Q.L
      (psiSection (B.grading (⊤ : S.Opens)) (veroneseSections Q.twisting) g)) = ⊤) :
    DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom
          (B.grading (⊤ : S.Opens)) hk (veroneseSections P.twisting) hgenP
      = DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom
          (B.grading (⊤ : S.Opens)) hk (veroneseSections Q.twisting) hgenQ := by
  obtain ⟨β, γ, h1, hψ⟩ := hPQ
  have h1' : γ.hom.app 1 = P.oneIso.hom ≫ β.hom ≫ Q.oneIso.inv := by
    simpa only [pieceOneIso, Iso.trans_hom, Iso.symm_hom, Category.assoc] using h1
  refine DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom_eq_of_isoFamily
    _ hk hgenP hgenQ β (comparisonFamily γ) (fun y ↦ ?_)
    (comparisonFamily_toFun P.twisting Q.twisting γ hψ)
  exact unitorPow_comparisonFamily_one β γ
    (fun u ↦ by
      have computation := val_app_of_eq_comp_inv (γ.hom.app 1) P.oneIso.hom β.hom
        Q.oneIso ⊤ u h1'
      convert computation using 1 <;> rfl) y

/-- The classifying morphism `T ⟶ U_d` of a quadruple over an affine base. -/
def Quadruple.classifyingHom [IsAffine S] (hk : 0 < k)
    (hqc : ∀ n : ℤ, ((situationAlgebra B).piece n).IsQuasicoherent)
    (P : Quadruple f (situationAlgebra B) (k : ℤ)) :
    T ⟶ (AlgebraicGeometry.Proj.degreeOpen (B.grading (⊤ : S.Opens)) k).toScheme :=
  DCAG.AlgebraicGeometry.ProjTripleClassifying.classifyingHom (B.grading (⊤ : S.Opens)) hk
    (veroneseSections P.twisting) (Quadruple.iSup_nonvanishingOpen_psiSection_eq_top hqc P)

/-- The map from `F_d(T)` to the morphisms `T ⟶ U_d` that sends the class of a quadruple to its
classifying morphism. -/
def Quadruple.classifyingHomOfClass [IsAffine S] (hk : 0 < k)
    (hqc : ∀ n : ℤ, ((situationAlgebra B).piece n).IsQuasicoherent) :
    Quotient (Quadruple.setoid f (situationAlgebra B) (k : ℤ)) →
      (T ⟶ (AlgebraicGeometry.Proj.degreeOpen (B.grading (⊤ : S.Opens)) k).toScheme) :=
  Quotient.lift (Quadruple.classifyingHom hk hqc) fun P Q hPQ ↦
    Quadruple.classifyingHom_eq_of_strictlyEquivalent hk P Q hPQ _ _

end Quadruple

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf
