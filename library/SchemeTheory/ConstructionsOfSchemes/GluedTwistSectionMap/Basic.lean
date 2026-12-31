/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GluedTwistSectionMap/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.GluedTwistChartData.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjFlat.Twists

/-!
# The maps from a graded algebra to the glued twists over the affine opens

Let `A` be a quasi-coherent graded algebra over a scheme `S`. Over an affine open `U`, a homogeneous
section of `A` of degree `n` defines a section of the `n`-th glued twist over the inverse image of
`U`, and this map is `Γ(S, U)`-linear [Stacks, Tag 01NR].

## Main definitions

* `gluedMapSection`: the map from sections of `𝒪(n)` over an open `V` of `Proj A(U)` to sections of
  the glued twist over the image of `V`.
* `PsiGluedChart`: over every affine open `U` of the base, `ψ(a)` is the section of the glued twist
  which corresponds to the global section of `𝒪(n)` on `Proj A(U)` defined by `a`.
* `mk`: the twist datum of a graded algebra `B` whose homogeneous parts are the glued twists, for
  isomorphisms with the twisting sheaves compatible with products and maps from the homogeneous
  parts of `A` to the glued twists compatible with them.
* `gluedDegreeSection`: the section of the `n`-th glued twist over the inverse image of `U` defined
  by a homogeneous section of `A` of degree `n` over `U`.
* `psiGluedAffine`: the `Γ(S, U)`-linear map from the homogeneous sections of `A` of degree `n` over
  `U` to the sections of the `n`-th glued twist over the inverse image of `U`.

## Main results

* `chartData_mapSection`: for a graded algebra whose homogeneous parts are isomorphic to the glued
  twists, the isomorphism with the twisting sheaf on `Proj A(U)` is on sections `gluedMapSection`
  followed by the inverse of `e`.
* `psiChart_of_psiGluedChart`: maps to the glued twists which carry a homogeneous section to the
  corresponding section of the twists give such maps to every graded algebra whose homogeneous parts
  are isomorphic to the glued twists.
* `chart_appTop`: the pullback of a function `r` on `U` to `Proj A(U)` is the global function of the
  image of `r` in the degree-zero part of `A(U)`.
* `degreeSection_smul`: the global section of `𝒪(n)` defined by `r • y` is the product of the global
  function of `r` and the global section defined by `y`.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MP](https://stacks.math.columbia.edu/tag/01MP)
* [Stacks Project, Tag 01MZ](https://stacks.math.columbia.edu/tag/01MZ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ChartTransRelativeProj
open DCAG.AlgebraicGeometry.ProjInclusionDegreeSection
open DCAG.AlgebraicGeometry.ProjStalkGlobalSections
open DCAG.AlgebraicGeometry.ProjTwistSections
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.GluedTwistSectionMap

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose AlgebraicGeometry.Proj
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-! ### The chart comparison of the glued twist, on sections -/

/-- The map from sections of `𝒪(n)` over an open `V` of `Proj A(U)` to sections of the glued twist
over the image of `V`. -/
def gluedMapSection (n : ℤ) (U : S.Opens)
    (hU : IsAffineOpen U) (V : (AlgebraicGeometry.Proj (A.grading U)).Opens)
    (a : (twistingSheaf (A.grading U) n).val.obj (op V)) :
    (gluedTwist A n).val.obj (op ((relativeProj A).chart U hU ''ᵁ V)) :=
  (Scheme.Modules.restrictAppIso ((relativeProj A).chart U hU) (gluedTwist A n) V).hom
    ((VeryAmpleTwist.gluedChartIso A n U hU).inv.val.app (op V) a)

/-! ### The maps on homogeneous sections -/

/-- Over every affine open `U` of the base, `ψ(a)` is the section of the glued twist which
corresponds to the global section of `𝒪(n)` on `Proj A(U)` defined by `a`. -/
def PsiGluedChart
    (psi : ∀ n : ℕ, A.piece (n : ℤ) ⟶
      (Scheme.Modules.pushforward (relativeProj A).toBase).obj
        (gluedTwist A (n : ℤ))) : Prop :=
  ∀ (U : S.Opens) (hU : IsAffineOpen U) (n : ℕ) (a : A.sectionPieces U n),
    gluedMapSection (n : ℤ) U hU ⊤
        (degreeSection (A.grading U) n
          ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩) =
      (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU).symm ▸
        ((psi n).val.app (op U) a)

/-! ### Graded algebras whose homogeneous parts are the glued twists -/

/-- A morphism of sheaves of modules commutes with transport along an equality of opens. -/
theorem app_eqRec_symm {M N : (relativeProj A).scheme.Modules} (φ : M ⟶ N)
    {W₁ W₂ : (relativeProj A).scheme.Opens} (h : W₁ = W₂) (y : M.val.obj (op W₂)) :
    φ.val.app (op W₁) (h.symm ▸ y : M.val.obj (op W₁)) =
      (h.symm ▸ φ.val.app (op W₂) y : N.val.obj (op W₁)) := by
  cases h
  rfl

/-- For a graded algebra whose homogeneous parts are isomorphic to the glued twists, the isomorphism
with the twisting sheaf on `Proj A(U)` is on sections `gluedMapSection` followed by the inverse of
`e`. -/
theorem chartData_mapSection
    (B : SchemeGradedAlgebra (relativeProj A).scheme)
    (e : ∀ n : ℤ, B.piece n ≅ gluedTwist A n) (U : S.Opens) (hU : IsAffineOpen U)
    (n : ℤ) (V : (AlgebraicGeometry.Proj (A.grading U)).Opens)
    (a : (twistingSheaf (A.grading U) n).val.obj (op V)) :
    (GluedTwistChartData.chartData B e).mapSection U hU n V a =
      (e n).inv.val.app (op ((relativeProj A).chart U hU ''ᵁ V))
        (gluedMapSection n U hU V a) :=
  rfl

/-- Maps to the glued twists which carry a homogeneous section to the corresponding section of the
twists give such maps to every graded algebra whose homogeneous parts are isomorphic to the glued
twists. -/
theorem psiChart_of_psiGluedChart
    (B : SchemeGradedAlgebra (relativeProj A).scheme)
    (e : ∀ n : ℤ, B.piece n ≅ gluedTwist A n)
    {psi : ∀ n : ℕ, A.piece (n : ℤ) ⟶
      (Scheme.Modules.pushforward (relativeProj A).toBase).obj
        (gluedTwist A (n : ℤ))}
    (hpsi : PsiGluedChart psi) :
    ProjTwistCompatibility.PsiChart (GluedTwistChartData.chartData B e)
      fun n ↦ psi n ≫
        (Scheme.Modules.pushforward (relativeProj A).toBase).map (e (n : ℤ)).inv := by
  intro U hU n a
  refine Eq.trans (chartData_mapSection B e U hU (n : ℤ) ⊤ _) ?_
  refine Eq.trans (congrArg ((e (n : ℤ)).inv.val.app
    (op ((relativeProj A).chart U hU ''ᵁ (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens))))
    (hpsi U hU n a)) ?_
  exact app_eqRec_symm (e (n : ℤ)).inv
    (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU) _

/-! ### Functions on the base -/

section Scalars

variable (A)

/-- On `D₊(f)`, the pullback of a function `r` on `U` to `Proj A(U)` is the function of the image of
`r` in the degree-zero part of `A(U)`. -/
theorem chart_appTop_basicOpen (U : S.Opens) (hU : IsAffineOpen U)
    (h : (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens) ≤
      ((relativeProj A).chart U hU ≫ (relativeProj A).toBase) ⁻¹ᵁ U) (r : Γ(S, U))
    (d : ℕ) (f : A.sectionRing U) (hf : f ∈ A.grading U d) (hd : 0 < d) :
    ((ProjectiveSpectrum.Proj.structureSheaf (A.grading U)).1.map
        (homOfLE (le_top : Proj.basicOpen (A.grading U) f ≤ ⊤)).op).hom
      ((((relativeProj A).chart U hU ≫ (relativeProj A).toBase).appLE U ⊤ h).hom r) =
    ((ProjectiveSpectrum.Proj.structureSheaf (A.grading U)).1.map
        (homOfLE (le_top : Proj.basicOpen (A.grading U) f ≤ ⊤)).op).hom
      (degreeZeroRingToGlobalSections (A.grading U) ⟨A.strHom U r, A.strHom_mem U r⟩) := by
  let _ := A.sectionRingAlgebra U
  refine Eq.trans ?_ (degreeZeroRingToGlobalSections_basicOpen (A.grading U) f
      ⟨A.strHom U r, A.strHom_mem U r⟩).symm
  refine Eq.trans (congrArg (fun φ : Γ(S, U) ⟶
      Γ(AlgebraicGeometry.Proj (A.grading U), Proj.basicOpen (A.grading U) f) ↦ φ.hom r)
      ((Scheme.Hom.appLE_map _ h
        (homOfLE (le_top : Proj.basicOpen (A.grading U) f ≤ ⊤)).op).trans
        (RelativeProjFlat.chart_appLE A U hU hf hd (le_top.trans h)))) ?_
  rfl

/-- The pullback of a function `r` on `U` to `Proj A(U)` is the global function of the image of `r`
in the degree-zero part of `A(U)`. -/
theorem chart_appTop (U : S.Opens) (hU : IsAffineOpen U)
    (h : (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens) ≤
      ((relativeProj A).chart U hU ≫ (relativeProj A).toBase) ⁻¹ᵁ U) (r : Γ(S, U)) :
    (((relativeProj A).chart U hU ≫ (relativeProj A).toBase).appLE U ⊤ h).hom r =
      degreeZeroRingToGlobalSections (A.grading U) ⟨A.strHom U r, A.strHom_mem U r⟩ := by
  refine Subtype.ext (funext fun x ↦ ?_)
  obtain ⟨d, g, hd, hg, hgx⟩ := ProjShared.exists_homogeneous_pos_notMem (A.grading U) x.1
  exact congrArg (fun s ↦ s.1 ⟨x.1, (hgx : x.1 ∈ Proj.basicOpen (A.grading U) g)⟩)
    (chart_appTop_basicOpen A U hU h r d g hg hd)

/-- The global section of `𝒪(n)` defined by a homogeneous element of degree `n` is the one defined
by the same element in degree zero of the shifted ring. -/
private theorem degreeSection_eq_degreeZero (U : S.Opens) (n : ℕ) (a : A.sectionPieces U n)
    (s : twistGrading (A.grading U) (n : ℤ) 0)
    (h : (s : A.sectionRing U) = DirectSum.of (A.sectionPieces U) n a) :
    degreeSection (A.grading U) n
        ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩ =
      degreeZeroToGlobalSections (A.grading U) (twistGrading (A.grading U) (n : ℤ)) s :=
  congrArg (degreeZeroToGlobalSections (A.grading U) (twistGrading (A.grading U) (n : ℤ)))
    (Subtype.ext h.symm)

/-- The global section of `𝒪(n)` defined by `r • y` is the product of the global function of `r` and
the global section defined by `y`. -/
theorem degreeSection_smul (U : S.Opens) (n : ℕ) (r : Γ(S, U))
    (y : A.sectionPieces U n) :
    degreeSection (A.grading U) n
        ⟨DirectSum.of (A.sectionPieces U) n (r • y), A.of_mem_grading U (r • y)⟩ =
      degreeZeroRingToGlobalSections (A.grading U) ⟨A.strHom U r, A.strHom_mem U r⟩ •
        degreeSection (A.grading U) n
          ⟨DirectSum.of (A.sectionPieces U) n y, A.of_mem_grading U y⟩ := by
  let _ : Module ((A.grading U) 0)
      ((twistingSheaf (A.grading U) (n : ℤ)).val.obj (op ⊤)) :=
    Module.compHom _ (degreeZeroRingToGlobalSections (A.grading U))
  exact (degreeSection_eq_degreeZero A U n (r • y)
      ((⟨A.strHom U r, A.strHom_mem U r⟩ : A.grading U 0) •
        ⟨DirectSum.of (A.sectionPieces U) n y,
          mem_twistGrading_zero (A.grading U) ⟨_, A.of_mem_grading U y⟩⟩)
      (A.strHom_mul_of U r y)).trans (LinearMap.map_smul _ _ _)

end Scalars

/-! ### The map over an affine open -/

section Affine

/-- A section of a module over the inverse image of `U`, as a section of the direct image over `U`.
-/
def pushTransport (M : (relativeProj A).scheme.Modules) (U : S.Opens)
    {W : (relativeProj A).scheme.Opens} (hW : W = (relativeProj A).toBase ⁻¹ᵁ U)
    (z : Γ(M, W)) : Γ((Scheme.Modules.pushforward (relativeProj A).toBase).obj M, U) :=
  (show Γ(M, (relativeProj A).toBase ⁻¹ᵁ U) from hW ▸ z)

/-- The map `pushTransport` is additive. -/
theorem pushTransport_add (M : (relativeProj A).scheme.Modules) (U : S.Opens)
    {W : (relativeProj A).scheme.Opens} (hW : W = (relativeProj A).toBase ⁻¹ᵁ U)
    (z w : Γ(M, W)) :
    pushTransport M U hW (z + w) = pushTransport M U hW z + pushTransport M U hW w := by
  cases hW
  rfl

/-- The map `pushTransport` is linear over the functions on `U`. -/
theorem pushTransport_smul (M : (relativeProj A).scheme.Modules) (U : S.Opens)
    {W : (relativeProj A).scheme.Opens} (hW : W = (relativeProj A).toBase ⁻¹ᵁ U)
    (e : W ≤ (relativeProj A).toBase ⁻¹ᵁ U) (r : Γ(S, U)) (z : Γ(M, W)) :
    pushTransport M U hW (((relativeProj A).toBase.appLE U W e).hom r • z) =
      r • pushTransport M U hW z := by
  cases hW
  exact congrArg (fun w ↦ w • z)
    (ConcreteCategory.congr_hom
      (Scheme.Hom.appLE_eq_app (f := (relativeProj A).toBase) (U := U)) r)

/-- Transport along an equality of opens undoes `pushTransport`. -/
theorem eqRec_pushTransport (M : (relativeProj A).scheme.Modules) (U : S.Opens)
    {W : (relativeProj A).scheme.Opens} (hW : W = (relativeProj A).toBase ⁻¹ᵁ U)
    (z : Γ(M, W)) : (hW.symm ▸ pushTransport M U hW z : Γ(M, W)) = z := by
  cases hW
  rfl

variable (A)

/-- The inverse image of `U` in `Proj A(U)` is everything. -/
theorem chart_comp_preimage (U : S.Opens) (hU : IsAffineOpen U) :
    ((relativeProj A).chart U hU ≫ (relativeProj A).toBase) ⁻¹ᵁ U = ⊤ := by
  rw [Scheme.Hom.comp_preimage,
    ← RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU,
    Scheme.Hom.preimage_image_eq]

/-- The global section of `𝒪(n)` defined by a homogeneous element is additive in this element. -/
theorem degreeSection_of_add (U : S.Opens) (n : ℕ) (a b : A.sectionPieces U n) :
    degreeSection (A.grading U) n
        ⟨DirectSum.of (A.sectionPieces U) n (a + b), A.of_mem_grading U (a + b)⟩ =
      degreeSection (A.grading U) n
          ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩ +
        degreeSection (A.grading U) n
          ⟨DirectSum.of (A.sectionPieces U) n b, A.of_mem_grading U b⟩ := by
  exact (degreeSection_eq_degreeZero A U n (a + b)
    (⟨DirectSum.of (A.sectionPieces U) n a,
        mem_twistGrading_zero (A.grading U) ⟨_, A.of_mem_grading U a⟩⟩ +
      ⟨DirectSum.of (A.sectionPieces U) n b,
        mem_twistGrading_zero (A.grading U) ⟨_, A.of_mem_grading U b⟩⟩)
    (map_add _ a b).symm).trans (map_add _ _ _)

/-- The map `gluedMapSection` is additive. -/
theorem gluedMapSection_add (n : ℤ) (U : S.Opens)
    (hU : IsAffineOpen U) (V : (AlgebraicGeometry.Proj (A.grading U)).Opens)
    (x y : (twistingSheaf (A.grading U) n).val.obj (op V)) :
    gluedMapSection n U hU V (x + y) =
      gluedMapSection n U hU V x + gluedMapSection n U hU V y :=
  (congrArg (fun z ↦ (Scheme.Modules.restrictAppIso ((relativeProj A).chart U hU)
      (gluedTwist A n) V).hom z)
    (map_add ((VeryAmpleTwist.gluedChartIso A n U hU).inv.val.app (op V)).hom x y)).trans
    (map_add _ _ _)

/-- The global function on `Proj A(U)` of a function `r` on `U` corresponds to the pullback of `r`
to the inverse image of `U` in the relative `Proj`. -/
theorem chart_appIso_inv_appTop (U : S.Opens) (hU : IsAffineOpen U)
    (e : (relativeProj A).chart U hU ''ᵁ ⊤ ≤ (relativeProj A).toBase ⁻¹ᵁ U) (r : Γ(S, U)) :
    ((((relativeProj A).chart U hU).appIso
          (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens)).inv
        (degreeZeroRingToGlobalSections (A.grading U) ⟨A.strHom U r, A.strHom_mem U r⟩)) =
      (((relativeProj A).toBase.appLE U ((relativeProj A).chart U hU ''ᵁ ⊤) e).hom r) := by
  have hpre := (chart_comp_preimage A U hU).ge
  have key : ((relativeProj A).toBase.appLE U ((relativeProj A).chart U hU ''ᵁ ⊤) e ≫
      (((relativeProj A).chart U hU).appIso
        (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens)).hom) =
      ((relativeProj A).chart U hU ≫ (relativeProj A).toBase).appLE U ⊤ hpre := by
    rw [Scheme.Hom.appIso_hom', Scheme.Hom.appLE_comp_appLE]
  refine Eq.trans (congrArg
    (fun w ↦ (((relativeProj A).chart U hU).appIso
      (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens)).inv w)
    ((chart_appTop A U hU hpre r).symm.trans
      (ConcreteCategory.congr_hom key.symm r))) ?_
  exact ConcreteCategory.congr_hom
    (((relativeProj A).chart U hU).appIso
      (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens)).hom_inv_id _

/-- The section of the `n`-th glued twist over the inverse image of `U` defined by a homogeneous
section of `A` of degree `n` over `U`. -/
def gluedDegreeSection (n : ℕ) (U : S.Opens) (hU : IsAffineOpen U) (a : A.sectionPieces U n) :
    Γ((Scheme.Modules.pushforward (relativeProj A).toBase).obj
      (gluedTwist A (n : ℤ)), U) :=
  pushTransport (gluedTwist A (n : ℤ)) U
    (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU)
    (gluedMapSection (n : ℤ) U hU ⊤
      (degreeSection (A.grading U) n
        ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩))

/-- The section `gluedDegreeSection` corresponds to the global section of `𝒪(n)` on `Proj A(U)`
defined by `a`. -/
theorem gluedMapSection_degreeSection (n : ℕ)
    (U : S.Opens) (hU : IsAffineOpen U) (a : A.sectionPieces U n) :
    gluedMapSection (n : ℤ) U hU ⊤
        (degreeSection (A.grading U) n
          ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩) =
      (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU).symm ▸
        gluedDegreeSection A n U hU a :=
  (eqRec_pushTransport (gluedTwist A (n : ℤ)) U
    (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU) _).symm

/-- The map `gluedDegreeSection` is additive. -/
theorem gluedDegreeSection_add (n : ℕ) (U : S.Opens)
    (hU : IsAffineOpen U) (a b : A.sectionPieces U n) :
    gluedDegreeSection A n U hU (a + b) =
      gluedDegreeSection A n U hU a + gluedDegreeSection A n U hU b :=
  (congrArg (pushTransport (gluedTwist A (n : ℤ)) U
      (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU))
    ((congrArg (gluedMapSection (n : ℤ) U hU ⊤)
      (degreeSection_of_add A U n a b)).trans
      (gluedMapSection_add A (n : ℤ) U hU ⊤ _ _))).trans
    (pushTransport_add _ U _ _ _)

/-- The section of the glued twist which corresponds to the global section defined by `r • a` is the
product of the pullback of `r` and the section which corresponds to `a`. -/
theorem gluedMapSection_degreeSection_smul (n : ℕ)
    (U : S.Opens) (hU : IsAffineOpen U) (r : Γ(S, U)) (a : A.sectionPieces U n) :
    gluedMapSection (n : ℤ) U hU ⊤
        (degreeSection (A.grading U) n
          ⟨DirectSum.of (A.sectionPieces U) n (r • a), A.of_mem_grading U (r • a)⟩) =
      ((gluedTwist A (n : ℤ)).smul
          (((relativeProj A).toBase.appLE U ((relativeProj A).chart U hU ''ᵁ ⊤)
            (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU).le).hom r)).asHom.hom
        (gluedMapSection (n : ℤ) U hU ⊤
          (degreeSection (A.grading U) n
            ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩)) :=
  ((congrArg (gluedMapSection (n : ℤ) U hU ⊤)
      (degreeSection_smul A U n r a)).trans
    ((congrArg (fun z ↦ (Scheme.Modules.restrictAppIso ((relativeProj A).chart U hU)
          (gluedTwist A (n : ℤ)) ⊤).hom z)
        (((VeryAmpleTwist.gluedChartIso A (n : ℤ) U hU).inv.val.app
          (op (⊤ : (AlgebraicGeometry.Proj (A.grading U)).Opens))).hom.map_smul _ _)).trans
      (Scheme.Modules.smul_restrictAppIso_hom_apply _ _ _ _ _))).trans
    (congrArg (fun s ↦ ((gluedTwist A (n : ℤ)).smul s).asHom.hom
        (gluedMapSection (n : ℤ) U hU ⊤
          (degreeSection (A.grading U) n
            ⟨DirectSum.of (A.sectionPieces U) n a, A.of_mem_grading U a⟩)))
      (chart_appIso_inv_appTop A U hU
        (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU).le r))

/-- The map `gluedDegreeSection` is linear over the functions on `U`. -/
theorem gluedDegreeSection_smul (n : ℕ) (U : S.Opens)
    (hU : IsAffineOpen U) (r : Γ(S, U)) (a : A.sectionPieces U n) :
    gluedDegreeSection A n U hU (r • a) = r • gluedDegreeSection A n U hU a :=
  (congrArg (pushTransport (gluedTwist A (n : ℤ)) U
      (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU))
    (gluedMapSection_degreeSection_smul A n U hU r a)).trans
    (pushTransport_smul (gluedTwist A (n : ℤ)) U
      (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU)
      (RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU).le r _)

/-- The `Γ(S, U)`-linear map from the homogeneous sections of `A` of degree `n` over `U` to the
sections of the `n`-th glued twist over the inverse image of `U`. -/
def psiGluedAffine (n : ℕ) (U : S.Opens) (hU : IsAffineOpen U) :
    A.sectionPieces U n →ₗ[Γ(S, U)]
      Γ((Scheme.Modules.pushforward (relativeProj A).toBase).obj
        (gluedTwist A (n : ℤ)), U) where
  toFun := gluedDegreeSection A n U hU
  map_add' := gluedDegreeSection_add A n U hU
  map_smul' := gluedDegreeSection_smul A n U hU

end Affine

/-! ### The twist datum -/

/-- The twist datum of a graded algebra `B` whose homogeneous parts are the glued twists, for
isomorphisms with the twisting sheaves compatible with products and maps from the homogeneous parts
of `A` to the glued twists compatible with them. -/
def mk
    (B : SchemeGradedAlgebra (relativeProj A).scheme)
    (e : ∀ n : ℤ, B.piece n ≅ gluedTwist A n)
    (hD : IsGradedChartIso (GluedTwistChartData.chartData B e))
    (psi : ∀ n : ℕ, A.piece (n : ℤ) ⟶
      (Scheme.Modules.pushforward (relativeProj A).toBase).obj
        (gluedTwist A (n : ℤ)))
    (hpsi : PsiGluedChart psi) : TwistData A :=
  GluedTwistChartData.mk B e hD
    (fun n ↦ psi n ≫
      (Scheme.Modules.pushforward (relativeProj A).toBase).map (e (n : ℤ)).inv)
    (psiChart_of_psiGluedChart B e hpsi)

end DCAG.AlgebraicGeometry.GluedTwistSectionMap

end
