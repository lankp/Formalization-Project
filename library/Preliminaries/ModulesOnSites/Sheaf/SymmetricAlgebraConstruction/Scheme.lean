/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SymmetricAlgebraConstruction/Scheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.UniversalProperty

/-!
# The symmetric algebra of a sheaf of modules on a scheme

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.symmetricAlgebra`: the sheaf of graded algebras `Sym(F)`.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isSymmetricAlgebra_symmetricAlgebra`: its universal property.

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite PresheafOfModules TopologicalSpace

universe u

namespace SheafOfModules.GradedAlgebra

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}
  {M N : SheafOfModules.{u} R} {A : GradedAlgebra.{u, u} R}

/-- The universal property of the symmetric algebra, transported along an isomorphism of the
generating module sheaf. -/
theorem isSymmetricAlgebra_of_iso_source (e : M ≅ N) {ι : M ⟶ A.piece 1}
    (h : IsSymmetricAlgebra A ι) : IsSymmetricAlgebra A (e.inv ≫ ι) := by
  refine ⟨fun U s u => h.1 U (e.inv.val.app U s) (e.inv.val.app U u), fun B κ hκ => ?_⟩
  obtain ⟨g, hg, hgu⟩ := h.2 B (e.hom ≫ κ)
    fun U s u => hκ U (e.hom.val.app U s) (e.hom.val.app U u)
  refine ⟨g, ?_, fun h' hh' => hgu h' ?_⟩
  · change (e.inv ≫ ι) ≫ g.app 1 = κ
    rw [Category.assoc, hg, ← Category.assoc, e.inv_hom_id, Category.id_comp]
  · have hh'' : (e.inv ≫ ι) ≫ h'.app 1 = κ := hh'
    change ι ≫ h'.app 1 = e.hom ≫ κ
    rw [← hh'', ← Category.assoc, ← Category.assoc, e.hom_inv_id, Category.id_comp]

end SheafOfModules.GradedAlgebra

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u}) (F : SheafOfModules.{u} X.ringCatSheaf)

/-! ### The two instance arguments on the ring map -/

/-- The identity of the sheaf of rings of a scheme is locally injective. -/
theorem isLocallyInjective_id_ringCatSheaf :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (X : TopCat))
      (𝟙 X.ringCatSheaf.obj) :=
  inferInstance

/-- The identity of the sheaf of rings of a scheme is locally surjective. -/
theorem isLocallySurjective_id_ringCatSheaf :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (X : TopCat))
      (𝟙 X.ringCatSheaf.obj) :=
  inferInstance

/-! ### The symmetric algebra -/

/-- The symmetric algebra `Sym(F)` of a module sheaf on a scheme, as a sheaf of graded algebras over
the scheme's sheaf of rings: the degreewise sheafification of the presheaf `U ↦
Symⁿ_{𝒪_X(U)}(F(U))`. -/
@[ega "II 1.7.4" "special case"]
noncomputable def symmetricAlgebra : SheafOfModules.GradedAlgebra.{u, u} X.ringCatSheaf :=
  @PresheafOfModules.symmetricAlgebraSheafify.{u, u, u, u} _ _ _ X.sheaf.obj X.ringCatSheaf
    (𝟙 X.ringCatSheaf.obj) (isLocallyInjective_id_ringCatSheaf X)
    (isLocallySurjective_id_ringCatSheaf X) inferInstance inferInstance F.val

/-- The sheafification of `F` along the identity ring map is `F`: the counit of
`PresheafOfModules.sheafificationAdjunction` is an isomorphism, and `F` is already a sheaf. -/
noncomputable def sheafificationIso :
    (PresheafOfModules.sheafification (α := 𝟙 X.ringCatSheaf.obj)).obj F.val ≅ F :=
  (asIso (PresheafOfModules.sheafificationAdjunction (𝟙 X.ringCatSheaf.obj)).counit).app F

/-- The degree-one generator of `Sym(F)`, out of `F` itself: the sheafified generator of the
sectionwise symmetric algebra, precomposed with `sheafificationIso`. -/
noncomputable def symmetricAlgebraGen : F ⟶ (symmetricAlgebra X F).piece 1 :=
  (sheafificationIso X F).inv ≫
    @PresheafOfModules.symmetricAlgebraSheafifyGen.{u, u, u, u} _ _ _ X.sheaf.obj X.ringCatSheaf
      (𝟙 X.ringCatSheaf.obj) (isLocallyInjective_id_ringCatSheaf X)
      (isLocallySurjective_id_ringCatSheaf X) inferInstance inferInstance F.val

/-- The sheaf of graded algebras `Sym(F)` has the universal property of the symmetric algebra of
`F`. -/
theorem isSymmetricAlgebra_symmetricAlgebra :
    SheafOfModules.GradedAlgebra.IsSymmetricAlgebra (symmetricAlgebra X F)
      (symmetricAlgebraGen X F) :=
  SheafOfModules.GradedAlgebra.isSymmetricAlgebra_of_iso_source (sheafificationIso X F)
    (@PresheafOfModules.isSymmetricAlgebra_symmetricAlgebraSheafify.{u, u, u, u} _ _ _
      X.sheaf.obj X.ringCatSheaf (𝟙 X.ringCatSheaf.obj) (isLocallyInjective_id_ringCatSheaf X)
      (isLocallySurjective_id_ringCatSheaf X) inferInstance inferInstance F.val)

/-- The parts of negative degree of `Sym(F)` are zero. -/
theorem isZero_symmetricAlgebra_piece (n : ℤ) (hn : n < 0) :
    IsZero ((symmetricAlgebra X F).piece n) :=
  @PresheafOfModules.isZero_symmetricAlgebraSheafify_piece.{u, u, u, u} _ _ _ X.sheaf.obj
    X.ringCatSheaf (𝟙 X.ringCatSheaf.obj) (isLocallyInjective_id_ringCatSheaf X)
    (isLocallySurjective_id_ringCatSheaf X) inferInstance inferInstance F.val n hn

/-- A local section of `Sym(F)` in a negative degree vanishes. -/
theorem symmetricAlgebra_piece_eq_zero (n : ℤ) (hn : n < 0) (W : (Opens X)ᵒᵖ)
    (x : ((symmetricAlgebra X F).piece n).val.obj W) : x = 0 :=
  @PresheafOfModules.symmetricAlgebraSheafify_piece_eq_zero.{u, u, u, u} _ _ _ X.sheaf.obj
    X.ringCatSheaf (𝟙 X.ringCatSheaf.obj) (isLocallyInjective_id_ringCatSheaf X)
    (isLocallySurjective_id_ringCatSheaf X) inferInstance inferInstance F.val n hn W x

end AlgebraicGeometry.Scheme.Modules
