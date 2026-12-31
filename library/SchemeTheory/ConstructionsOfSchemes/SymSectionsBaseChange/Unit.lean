/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymSectionsBaseChange/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SymGenDegreeOne.Sections
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme
public import SchemeTheory.ConstructionsOfSchemes.FromSpecImageTop

/-!
# Sections of a homogeneous piece of a symmetric algebra over an affine open, as an isomorphism

Let `X` be a scheme, `E` a quasi-coherent `𝒪_X`-module and `V` an affine open. The piece of degree
`n` of `Sym(E)` is the sheaf associated to `U ↦ Sym^n_{Γ(X, U)}(Γ(E, U))`, and the map
`Sym^n_{Γ(X, V)}(Γ(E, V)) ⟶ Γ(Sym^n(E), V)` is an isomorphism. Its surjectivity is
`DCAG.SymGraded.AffinePieces.surjective_sheafifyUnit_image_top`; this file adds the injectivity.

## Main definitions

* `DCAG.SymGraded.AffinePieces.pieceSectionsEquiv`: the additive isomorphism.

## Main results

* `DCAG.PresheafOfModules.injective_sheafifyUnit_app_iff`: for a locally bijective morphism `u` from
  a presheaf `P` to a sheaf, the map from `P` to its sheafification is injective on the sections
  over an object if and only if `u` is.
* `DCAG.PresheafOfModules.injective_sheafifyUnit_app_of_surjective`: this injectivity passes along a
  locally bijective morphism that is surjective on the sections over the object.
* `DCAG.SymGraded.AffinePieces.bijective_sheafifyUnit_image_top`: the bijectivity over an affine
  open.

## References

* [Stacks Project, Tag 01CG](https://stacks.math.columbia.edu/tag/01CG)
* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open DCAG.AlgebraicGeometry.ImmersionRestrict
open scoped TensorProduct

namespace DCAG.PresheafOfModules

universe v u t a

section Unit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- The sheafification of a locally bijective morphism is bijective on the sections over `Z`. -/
private theorem bijective_sheafification_map_app {P Q : _root_.PresheafOfModules.{a} R₀}
    (u : P ⟶ Q) (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u) (Z : Cᵒᵖ) :
    Function.Bijective fun x ↦
      _root_.PresheafOfModules.Hom.app
        (((_root_.PresheafOfModules.sheafification.{a} α).map u).val) Z x := by
  have := hinj
  have := hsurj
  have := isIso_sheafification_map_of_isLocallyBijective α u
  have : IsIso ((( _root_.PresheafOfModules.sheafification.{a} α).map u).val) :=
    inferInstanceAs (IsIso ((SheafOfModules.forget R).map
      ((_root_.PresheafOfModules.sheafification.{a} α).map u)))
  exact bijective_hom_app (((_root_.PresheafOfModules.sheafification.{a} α).map u).val) Z

/-- Let `u : P ⟶ N` be locally bijective with `N` a sheaf of modules. The map from `P` to its
sheafification is injective on the sections over `Z` if and only if `u` is. -/
theorem injective_sheafifyUnit_app_iff {P : _root_.PresheafOfModules.{a} R₀}
    (N : SheafOfModules.{a} R)
    (u : P ⟶ (SheafOfModules.forget R ⋙ _root_.PresheafOfModules.restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u) (Z : Cᵒᵖ) :
    (Function.Injective fun x ↦
        _root_.PresheafOfModules.Hom.app (_root_.PresheafOfModules.sheafifyUnit α P) Z x) ↔
      (Function.Injective fun x ↦ _root_.PresheafOfModules.Hom.app u Z x) := by
  have hpsi := bijective_sheafification_map_app α u hinj hsurj Z
  have hN := bijective_sheafifyUnit_forget α N Z
  have hnat := fun x ↦ _root_.PresheafOfModules.unit_naturality_apply (α := α) u Z x
  exact ⟨fun h x y hxy ↦ h (hpsi.1 ((hnat x).trans ((congrArg _ hxy).trans (hnat y).symm))),
    fun h x y hxy ↦ h (hN.1 ((hnat x).symm.trans ((congrArg _ hxy).trans (hnat y))))⟩

/-- Let `v : P ⟶ Q` be locally bijective, and surjective on the sections over `Z`. If the map from
`P` to its sheafification is injective on the sections over `Z`, so is the one from `Q`. -/
theorem injective_sheafifyUnit_app_of_surjective
    {P Q : _root_.PresheafOfModules.{a} R₀} (v : P ⟶ Q)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J v)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J v) (Z : Cᵒᵖ)
    (hv : Function.Surjective fun x ↦ _root_.PresheafOfModules.Hom.app v Z x)
    (hP : Function.Injective fun x ↦
      _root_.PresheafOfModules.Hom.app (_root_.PresheafOfModules.sheafifyUnit α P) Z x) :
    Function.Injective fun x ↦
      _root_.PresheafOfModules.Hom.app (_root_.PresheafOfModules.sheafifyUnit α Q) Z x := by
  have hpsi := bijective_sheafification_map_app α v hinj hsurj Z
  have hnat := fun x ↦ _root_.PresheafOfModules.unit_naturality_apply (α := α) v Z x
  intro s t hst
  obtain ⟨x, hx⟩ := hv s
  obtain ⟨y, hy⟩ := hv t
  subst hx
  subst hy
  exact congrArg _ (hP (hpsi.1 ((hnat x).trans (hst.trans (hnat y).symm))))

end Unit

end DCAG.PresheafOfModules

namespace DCAG.SymGraded.AffinePieces

universe u

/-- The map from the presheaf of base changes of an `R`-module to its associated sheaf is injective
on global sections. -/
theorem injective_toTilde_top {R : CommRingCat.{u}} (N : ModuleCat.{u} R) :
    Function.Injective fun x ↦ PresheafOfModules.Hom.app (AffineBaseChange.toTilde N)
      (op (⊤ : (Spec R).Opens)) x := by
  rw [show (⊤ : (Spec R).Opens) = AffineBaseChange.specBasicOpen (1 : R) from
    PrimeSpectrum.basicOpen_one.symm]
  exact AffineBaseChange.injective_toTildeₗ_basicOpen N 1

/-- The comparison `toPiece` is bijective on global sections. -/
theorem bijective_toPiece_top {X : Scheme.{u}} (E : X.Modules) [E.IsQuasicoherent]
    {V : X.Opens} (hV : IsAffineOpen V) (n : ℤ) :
    Function.Bijective fun x ↦ PresheafOfModules.Hom.app (toPiece E hV n)
      (op (⊤ : (Spec Γ(X, V)).Opens)) x := by
  rw [show (⊤ : (Spec Γ(X, V)).Opens) = AffineBaseChange.specBasicOpen (1 : Γ(X, V)) from
    PrimeSpectrum.basicOpen_one.symm]
  exact bijective_toPieceₗ_basicOpen E hV n 1

variable {X : Scheme.{u}} (E : X.Modules) {V : X.Opens} (hV : IsAffineOpen V) (n : ℤ)

/-- The map from the presheaf of base changes of `Sym^n_{Γ(X, V)}(Γ(E, V))` to its sheafification is
injective on the global sections of `Spec Γ(X, V)`. -/
theorem injective_sheafifyUnit_affineBaseChange [E.IsQuasicoherent] :
    Function.Injective fun x ↦ PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
        (AffineBaseChange.presheaf (pieceAt E V n))) (op (⊤ : (Spec Γ(X, V)).Opens)) x := by
  refine (DCAG.PresheafOfModules.injective_sheafifyUnit_app_iff
    (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj) (tilde (pieceAt E V n))
    (AffineBaseChange.toTilde (pieceAt E V n))
    (AffineBaseChange.isLocallyInjective_toTilde (pieceAt E V n))
    (AffineBaseChange.isLocallySurjective_toTilde (pieceAt E V n)) (op ⊤)).2 ?_
  exact injective_toTilde_top _

/-- Restrict the presheaf of symmetric powers of degree `n` along `Spec Γ(X, V) ⟶ X`. The map from
it to its sheafification is injective on global sections. -/
theorem injective_sheafifyUnit_presheafRestrict [E.IsQuasicoherent] :
    Function.Injective fun x ↦ PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
        ((presheafRestrict hV.fromSpec).obj (siteGradedPiece E.val n)))
      (op (⊤ : (Spec Γ(X, V)).Opens)) x :=
  DCAG.PresheafOfModules.injective_sheafifyUnit_app_of_surjective _
    (toPiece E hV n) (isLocallyInjective_toPiece E hV n) (isLocallySurjective_toPiece E hV n)
    (op ⊤) (bijective_toPiece_top E hV n).2 (injective_sheafifyUnit_affineBaseChange E n)

/-- The map from `Sym^n_{Γ(X, W)}(Γ(E, W))` to the sections of degree `n` of `Sym(E)` over an affine
open `W` is injective. -/
theorem injective_sheafifyUnit_image_top [E.IsQuasicoherent] (W : X.Opens)
    (hW : hV.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V)).Opens) = W) :
    Function.Injective fun x ↦ PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n))
      (op W) x := by
  subst hW
  have hunitinj := DCAG.AlgebraicGeometry.SheafifyRestrict.isLocallyInjective_sheafifyUnit
    (siteGradedPiece E.val n)
  have hunitsurj := DCAG.AlgebraicGeometry.SheafifyRestrict.isLocallySurjective_sheafifyUnit
    (siteGradedPiece E.val n)
  exact (DCAG.PresheafOfModules.injective_sheafifyUnit_app_iff
    (𝟙 (Spec Γ(X, V)).ringCatSheaf.obj)
    ((Scheme.Modules.restrictFunctor hV.fromSpec).obj
      ((PresheafOfModules.sheafification (𝟙 X.ringCatSheaf.obj)).obj (siteGradedPiece E.val n)))
    ((presheafRestrict hV.fromSpec).map
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
    (isLocallyInjective_presheafRestrict_map hV.fromSpec
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
    (isLocallySurjective_presheafRestrict_map hV.fromSpec
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n)))
    (op ⊤)).1 (injective_sheafifyUnit_presheafRestrict E hV n)

/-- The map from `Sym^n_{Γ(X, W)}(Γ(E, W))` to the sections of degree `n` of `Sym(E)` over an affine
open `W` is bijective. -/
theorem bijective_sheafifyUnit_image_top [E.IsQuasicoherent] (W : X.Opens)
    (hW : hV.fromSpec ''ᵁ (⊤ : (Spec Γ(X, V)).Opens) = W) :
    Function.Bijective fun x ↦ PresheafOfModules.Hom.app
      (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n))
      (op W) x :=
  ⟨injective_sheafifyUnit_image_top E hV n W hW,
    surjective_sheafifyUnit_image_top E hV n W hW⟩

/-! ### The identification of the sections -/

/-- The additive map from `Sym^n_{Γ(X, V)}(Γ(E, V))` to the sections of degree `n` of `Sym(E)` over
an open `V`. -/
def pieceSectionsAddHom :
    gradedPiece (R := Γ(X, V)) Γ(E, V) n →+
      Γ((Scheme.Modules.symmetricAlgebra X E).piece n, V) :=
  (PresheafOfModules.Hom.app
    (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n))
      (op V)).hom.toAddMonoidHom

/-- For `V` affine and `E` quasi-coherent, the additive isomorphism of `Sym^n_{Γ(X, V)}(Γ(E, V))`
with the sections of degree `n` of `Sym(E)` over `V`. -/
def pieceSectionsEquiv [E.IsQuasicoherent] :
    gradedPiece (R := Γ(X, V)) Γ(E, V) n ≃+
      Γ((Scheme.Modules.symmetricAlgebra X E).piece n, V) :=
  AddEquiv.ofBijective (pieceSectionsAddHom E n)
    (bijective_sheafifyUnit_image_top E hV n V (hV.fromSpec_image_top))

/-- The isomorphism `pieceSectionsEquiv` is the map from the presheaf of symmetric powers to its
sheafification. -/
@[simp]
theorem pieceSectionsEquiv_apply [E.IsQuasicoherent]
    (x : gradedPiece (R := Γ(X, V)) Γ(E, V) n) :
    pieceSectionsEquiv E hV n x =
      PresheafOfModules.Hom.app
        (PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) (siteGradedPiece E.val n))
        (op V) x := rfl

end DCAG.SymGraded.AffinePieces

end
