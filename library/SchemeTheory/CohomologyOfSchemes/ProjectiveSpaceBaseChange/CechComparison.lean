/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceBaseChange/CechComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRingsExact
public import Preliminaries.CohomologyOfSheaves.CechOfSheavesOfModules.InjectiveVanishing
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.SitesAndSheaves.CechComplexComparison
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.CohomologyOfSchemes.PullbackSections.Qcqs

/-!
# The Čech complex of a covering under base change

Let `Y = X ×_S T` with projections `p : Y ⟶ X` and `k : Y ⟶ T`, where `S` and `T` are affine.  Let
`F` be a quasi-coherent `𝒪_X`-module and `U` a finite covering of `X` whose finite intersections are
affine.

## Main definitions

* `DCAG.AlgebraicGeometry.SectionsBaseChange.comparisonDeg`: the isomorphism of the base change of
  the sections of `F` over an intersection of members of `U` with the sections of `p^* F` over the
  preimage.
* `DCAG.AlgebraicGeometry.SectionsBaseChange.cechBaseChangeIso`: the isomorphism of the base change
  of the Čech complex of `F` and `U` with the Čech complex of `p^* F` and the preimages.

## Main results

* `DCAG.AlgebraicGeometry.SectionsBaseChange.preservesHomology_baseChange`: base change along a flat
  homomorphism preserves homology.

## References

* [Stacks Project, Tag 02KG](https://stacks.math.columbia.edu/tag/02KG)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
-/

@[expose] public noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry
open DCAG.CategoryTheory.CechComplex
open DCAG.Cohomology.CechSheaf (SectionRing coverObject sectionsPresheaf cechComplex
  inter_coverObject_left)
open scoped TensorProduct

namespace DCAG.AlgebraicGeometry.SectionsBaseChange

variable {S T X Y : Scheme.{u}} {q : T ⟶ S} {iX : X ⟶ S} {p : Y ⟶ X} {k : Y ⟶ T}

/-! ### The two change-of-rings functors -/

/-- The restriction of scalars from `Γ(X, ⊤)` to `Γ(S, ⊤)`. -/
public abbrev baseRestrictScalars (iX : X ⟶ S) :
    ModuleCat.{u} Γ(X, ⊤) ⥤ ModuleCat.{u} Γ(S, ⊤) :=
  ModuleCat.restrictScalars (iX.appLE ⊤ ⊤ (le_preimage_top iX ⊤)).hom

/-- The extension of scalars from `Γ(S, ⊤)` to `Γ(T, ⊤)`. -/
public abbrev baseExtendScalars (q : T ⟶ S) :
    ModuleCat.{u} Γ(S, ⊤) ⥤ ModuleCat.{u} Γ(T, ⊤) :=
  ModuleCat.extendScalars (q.appLE ⊤ ⊤ (le_preimage_top q ⊤)).hom

/-- The homomorphism of global sections of `Spec φ` is flat if `φ` is flat. -/
public theorem flat_appLE_Spec_map {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : RingHom.Flat φ.hom) :
    RingHom.Flat ((Spec.map φ).appLE ⊤ ⊤ (le_preimage_top (Spec.map φ) ⊤)).hom :=
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr hφ
  Flat.flat_appLE _ (isAffineOpen_top _) (isAffineOpen_top _) _

/-- The functor `Γ(T, ⊤) ⊗_{Γ(S, ⊤)} -` on `Γ(X, ⊤)`-modules preserves homology if `Γ(S, ⊤) ⟶ Γ(T,
⊤)` is flat. -/
public theorem preservesHomology_baseChange (iX : X ⟶ S) (q : T ⟶ S)
    (hq : RingHom.Flat (q.appLE ⊤ ⊤ (le_preimage_top q ⊤)).hom) :
    (baseRestrictScalars iX ⋙ baseExtendScalars q).PreservesHomology := by
  have h1 : Limits.PreservesFiniteLimits (baseExtendScalars q) :=
    ModuleCat.extendScalars_preservesFiniteLimits_of_flat'.{u, u} _ hq
  have : Limits.PreservesFiniteLimits (baseRestrictScalars iX ⋙ baseExtendScalars q) :=
    inferInstance
  have : Limits.PreservesFiniteColimits (baseRestrictScalars iX ⋙ baseExtendScalars q) :=
    inferInstance
  exact Functor.preservesHomologyOfExact _

/-! ### Reconciling the two scalar structures -/

/-- The two structures of a `Γ(S, ⊤)`-module on the sections of `F` over an open of `X` agree. -/
public def rescaleSource (iX : X ⟶ S) (F : X.Modules) (Z : Over (⊤ : X.Opens)) :
    letI := baseModule iX F Z.left
    (baseRestrictScalars iX).obj ((sectionsPresheaf (⊤ : X.Opens) F).obj (op Z)) ≅
      ModuleCat.of Γ(S, ⊤) Γ(F, Z.left) :=
  letI := baseModule iX F Z.left
  (ModuleCat.restrictScalarsComp'App
    (iX.appLE ⊤ ⊤ (le_preimage_top iX ⊤)).hom
    (X.presheaf.map (homOfLE (leOfHom Z.hom)).op).hom
    (iX.appLE ⊤ Z.left (le_preimage_top iX Z.left)).hom
    (by
      rw [← CommRingCat.hom_comp]
      exact congrArg CommRingCat.Hom.hom
        (Scheme.Hom.appLE_map iX (le_preimage_top iX ⊤) (homOfLE (leOfHom Z.hom)).op).symm)
    (ModuleCat.of Γ(X, Z.left) Γ(F, Z.left))).symm

/-- The isomorphism `rescaleSource` is the identity on sections. -/
@[simp]
public theorem rescaleSource_hom_apply (iX : X ⟶ S) (F : X.Modules) (Z : Over (⊤ : X.Opens))
    (a : Γ(F, Z.left)) :
    letI := baseModule iX F Z.left
    (rescaleSource iX F Z).hom a = a := rfl

/-- The two structures of a `Γ(T, ⊤)`-module on the sections of `G` over an open of `Y` agree. -/
public def rescaleTarget (k : Y ⟶ T) (G : Y.Modules) (Z : Over (⊤ : Y.Opens)) :
    letI := baseModule k G Z.left
    ModuleCat.of Γ(T, ⊤) Γ(G, Z.left) ≅
      (baseRestrictScalars k).obj ((sectionsPresheaf (⊤ : Y.Opens) G).obj (op Z)) :=
  letI := baseModule k G Z.left
  ModuleCat.restrictScalarsComp'App
    (k.appLE ⊤ ⊤ (le_preimage_top k ⊤)).hom
    (Y.presheaf.map (homOfLE (leOfHom Z.hom)).op).hom
    (k.appLE ⊤ Z.left (le_preimage_top k Z.left)).hom
    (by
      rw [← CommRingCat.hom_comp]
      exact congrArg CommRingCat.Hom.hom
        (Scheme.Hom.appLE_map k (le_preimage_top k ⊤) (homOfLE (leOfHom Z.hom)).op).symm)
    (ModuleCat.of Γ(Y, Z.left) Γ(G, Z.left))

/-- The isomorphism `rescaleTarget` is the identity on sections. -/
@[simp]
public theorem rescaleTarget_hom_apply (k : Y ⟶ T) (G : Y.Modules) (Z : Over (⊤ : Y.Opens))
    (a : Γ(G, Z.left)) :
    letI := baseModule k G Z.left
    (rescaleTarget k G Z).hom a = a := rfl

/-- The isomorphism of `Γ(T, ⊤)`-modules of the sections over two equal opens. -/
public def baseSectionsEq (k : Y ⟶ T) (G : Y.Modules) {V V' : Y.Opens} (hV : V = V') :
    letI := baseModule k G V
    letI := baseModule k G V'
    ModuleCat.of Γ(T, ⊤) Γ(G, V) ≅ ModuleCat.of Γ(T, ⊤) Γ(G, V') :=
  letI := baseModule k G V
  letI := baseModule k G V'
  { hom := ModuleCat.ofHom (baseResHom k G hV.ge)
    inv := ModuleCat.ofHom (baseResHom k G hV.le)
    hom_inv_id := by subst hV; ext a; simp [baseResHom]
    inv_hom_id := by subst hV; ext a; simp [baseResHom] }

/-- The isomorphism `baseSectionsEq hV` is the restriction of sections. -/
@[simp]
public theorem baseSectionsEq_hom_apply (k : Y ⟶ T) (G : Y.Modules) {V V' : Y.Opens}
    (hV : V = V') (a : Γ(G, V)) :
    letI := baseModule k G V
    letI := baseModule k G V'
    (baseSectionsEq k G hV).hom a = (G.presheaf.map (homOfLE hV.ge).op).hom a := rfl

/-! ### The degreewise comparison, as an isomorphism of modules -/

/-- For an affine open `W`, the isomorphism `Γ(T, ⊤) ⊗_{Γ(S, ⊤)} Γ(F, W) ≅ Γ(p^* F, p⁻¹W)`. -/
public def degreewiseIso (H : IsPullback p k iX q) [IsAffine S] [IsAffine T] (F : X.Modules)
    [F.IsQuasicoherent] {W : X.Opens} (hW : IsAffineOpen W) :
    letI := baseModule iX F W
    letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ W)
    (baseExtendScalars q).obj (ModuleCat.of Γ(S, ⊤) Γ(F, W)) ≅
      ModuleCat.of Γ(T, ⊤) Γ((Scheme.Modules.pullback p).obj F, p ⁻¹ᵁ W) :=
  letI := baseAlgebra q
  letI := baseModule iX F W
  letI := baseModule (p ≫ iX) ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ W)
  letI := baseModule k ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ W)
  letI := baseTower H ((Scheme.Modules.pullback p).obj F) (p ⁻¹ᵁ W)
  (LinearEquiv.ofBijective (sectionsBaseChangeMap H F W)
    (bijective_sectionsBaseChangeMap_of_isAffineOpen H F hW)).toModuleIso

/-! ### The cover and its preimage -/

section Cover

/-- The preimages of the members of a covering of `X` cover `Y`. -/
public theorem top_eq_iSup_preimage {ι : Type u} (U : ι → X.Opens)
    (hU : (⊤ : X.Opens) = ⨆ i, U i) (p : Y ⟶ X) : (⊤ : Y.Opens) = ⨆ i, p ⁻¹ᵁ U i :=
  (p.iSup_preimage_eq_top hU.symm).symm

/-- The products of members of the covering in the category of opens are affine if the finite
intersections are. -/
public theorem isAffineOpen_inter_coverObject {ι : Type u} (U : ι → X.Opens)
    (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (hUaff : ∀ {m : ℕ} (x : Fin (m + 1) → ι), IsAffineOpen (⨅ a, U (x a)))
    {m : ℕ} (x : Fin (m + 1) → ι) :
    IsAffineOpen (inter (coverObject U hU) x).left := by
  rw [inter_coverObject_left, inter_eq_iInf]
  exact hUaff x

/-- The preimage of an intersection of members is the intersection of the preimages. -/
public theorem preimage_inter_coverObject {ι : Type u} (U : ι → X.Opens)
    (hU : (⊤ : X.Opens) = ⨆ i, U i) (p : Y ⟶ X) {m : ℕ} (x : Fin (m + 1) → ι) :
    p ⁻¹ᵁ (inter (coverObject U hU) x).left =
      (inter (coverObject (fun i => p ⁻¹ᵁ U i) (top_eq_iSup_preimage U hU p)) x).left := by
  rw [inter_coverObject_left, inter_coverObject_left, inter_eq_iInf, inter_eq_iInf,
    DCAG.ProjectiveCohomology.preimage_iInf]

end Cover

/-! ### The comparison at one tuple -/

variable (H : IsPullback p k iX q)

/-- For members `U_{x 0}, …, U_{x m}` of the covering with intersection `W`, the isomorphism `Γ(T,
⊤) ⊗_{Γ(S, ⊤)} Γ(F, W) ≅ Γ(p^* F, p⁻¹W)`. -/
public def comparisonDeg [IsAffine S] [IsAffine T] (F : X.Modules) [F.IsQuasicoherent]
    {ι : Type u} (U : ι → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (hUaff : ∀ {m : ℕ} (x : Fin (m + 1) → ι), IsAffineOpen (⨅ a, U (x a)))
    {m : ℕ} (x : Fin (m + 1) → ι) :
    (baseRestrictScalars iX ⋙ baseExtendScalars q).obj
        ((sectionsPresheaf (⊤ : X.Opens) F).obj (op (inter (coverObject U hU) x))) ≅
      (baseRestrictScalars k).obj
        ((sectionsPresheaf (⊤ : Y.Opens) ((Scheme.Modules.pullback p).obj F)).obj
          (op (inter (coverObject (fun i => p ⁻¹ᵁ U i) (top_eq_iSup_preimage U hU p)) x))) :=
  (baseExtendScalars q).mapIso (rescaleSource iX F (inter (coverObject U hU) x)) ≪≫
    degreewiseIso H F (isAffineOpen_inter_coverObject U hU hUaff x) ≪≫
    baseSectionsEq k ((Scheme.Modules.pullback p).obj F)
      (preimage_inter_coverObject U hU p x) ≪≫
    rescaleTarget k ((Scheme.Modules.pullback p).obj F) _

/-- The isomorphisms `comparisonDeg` are compatible with the restrictions to smaller intersections.
-/
public theorem comparisonDeg_comm [IsAffine S] [IsAffine T] (F : X.Modules)
    [F.IsQuasicoherent] {ι : Type u} (U : ι → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (hUaff : ∀ {m : ℕ} (x : Fin (m + 1) → ι), IsAffineOpen (⨅ a, U (x a)))
    {m m' : ℕ} (x : Fin (m + 1) → ι) (h : Fin (m' + 1) → Fin (m + 1)) :
    (comparisonDeg H F U hU hUaff (x ∘ h)).hom ≫
        (baseRestrictScalars k).map ((sectionsPresheaf (⊤ : Y.Opens)
          ((Scheme.Modules.pullback p).obj F)).map
            (interMap (coverObject (fun i => p ⁻¹ᵁ U i) (top_eq_iSup_preimage U hU p)) x h).op) =
      (baseRestrictScalars iX ⋙ baseExtendScalars q).map
          ((sectionsPresheaf (⊤ : X.Opens) F).map (interMap (coverObject U hU) x h).op) ≫
        (comparisonDeg H F U hU hUaff x).hom := by
  apply ModuleCat.ExtendScalars.hom_ext
  intro a
  let := baseModule k ((Scheme.Modules.pullback p).obj F)
    (p ⁻¹ᵁ (inter (coverObject U hU) (x ∘ h)).left)
  let := baseModule k ((Scheme.Modules.pullback p).obj F)
    (p ⁻¹ᵁ (inter (coverObject U hU) x).left)
  change DCAG.Cohomology.Basis.res ((Scheme.Modules.pullback p).obj F).presheaf
        (leOfHom (interMap (coverObject (fun i => p ⁻¹ᵁ U i)
          (top_eq_iSup_preimage U hU p)) x h).left)
        (DCAG.Cohomology.Basis.res ((Scheme.Modules.pullback p).obj F).presheaf
          (preimage_inter_coverObject U hU p (x ∘ h)).ge
          ((1 : Γ(T, ⊤)) • pullbackUnitSections p F
            (inter (coverObject U hU) (x ∘ h)).left a)) =
      DCAG.Cohomology.Basis.res ((Scheme.Modules.pullback p).obj F).presheaf
        (preimage_inter_coverObject U hU p x).ge
        ((1 : Γ(T, ⊤)) • pullbackUnitSections p F (inter (coverObject U hU) x).left
          (DCAG.Cohomology.Basis.res F.presheaf
            (leOfHom (interMap (coverObject U hU) x h).left) a))
  have hnat : DCAG.Cohomology.Basis.res ((Scheme.Modules.pullback p).obj F).presheaf
        (Scheme.Hom.preimage_mono p (leOfHom (interMap (coverObject U hU) x h).left))
        (pullbackUnitSections p F (inter (coverObject U hU) (x ∘ h)).left a) =
      pullbackUnitSections p F (inter (coverObject U hU) x).left
        (DCAG.Cohomology.Basis.res F.presheaf
          (leOfHom (interMap (coverObject U hU) x h).left) a) :=
    (pullbackUnitSections_naturality p F
      (leOfHom (interMap (coverObject U hU) x h).left) a).symm
  rw [one_smul, one_smul, DCAG.Cohomology.Basis.res_res, ← hnat,
    DCAG.Cohomology.Basis.res_res]

/-! ### The comparison of Čech complexes -/

/-- The Čech complex of `p^* F` and the preimages `p⁻¹(U i)` is the base change along `Γ(S, ⊤) ⟶
Γ(T, ⊤)` of the Čech complex of `F` and `U`. -/
public def cechBaseChangeIso [IsAffine S] [IsAffine T] (F : X.Modules) [F.IsQuasicoherent]
    {ι : Type u} [Finite ι] (U : ι → X.Opens) (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (hUaff : ∀ {m : ℕ} (x : Fin (m + 1) → ι), IsAffineOpen (⨅ a, U (x a))) :
    ((baseRestrictScalars iX ⋙ baseExtendScalars q).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj
        (cechComplex.{u, u, u, u} (R := X.ringCatSheaf) (⊤ : X.Opens) U hU F) ≅
      ((baseRestrictScalars k).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (cechComplex.{u, u, u, u} (R := Y.ringCatSheaf) (⊤ : Y.Opens) (fun i => p ⁻¹ᵁ U i)
          (top_eq_iSup_preimage U hU p) ((Scheme.Modules.pullback p).obj F)) :=
  cechComparisonIsoOfAdditive _ _ _ _ _ _
    (fun x => comparisonDeg H F U hU hUaff x)
    (fun x h => comparisonDeg_comm H F U hU hUaff x h)

/-- The isomorphism `cechBaseChangeIso` for a covering of `Y` whose members are equal to the
preimages. -/
public def cechBaseChangeIsoOfPreimage [IsAffine S] [IsAffine T] (F : X.Modules)
    [F.IsQuasicoherent] {ι : Type u} [Finite ι] (U : ι → X.Opens)
    (hU : (⊤ : X.Opens) = ⨆ i, U i)
    (hUaff : ∀ {m : ℕ} (x : Fin (m + 1) → ι), IsAffineOpen (⨅ a, U (x a)))
    (U' : ι → Y.Opens) (hUU' : ∀ i, p ⁻¹ᵁ U i = U' i) (hU' : (⊤ : Y.Opens) = ⨆ i, U' i) :
    ((baseRestrictScalars iX ⋙ baseExtendScalars q).mapHomologicalComplex
          (ComplexShape.up ℕ)).obj
        (cechComplex.{u, u, u, u} (R := X.ringCatSheaf) (⊤ : X.Opens) U hU F) ≅
      ((baseRestrictScalars k).mapHomologicalComplex (ComplexShape.up ℕ)).obj
        (cechComplex.{u, u, u, u} (R := Y.ringCatSheaf) (⊤ : Y.Opens) U' hU'
          ((Scheme.Modules.pullback p).obj F)) := by
  obtain rfl : (fun i => p ⁻¹ᵁ U i) = U' := funext hUU'
  exact cechBaseChangeIso H F U hU hUaff

end DCAG.AlgebraicGeometry.SectionsBaseChange

end
