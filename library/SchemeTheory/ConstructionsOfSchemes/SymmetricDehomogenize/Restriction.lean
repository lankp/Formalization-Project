/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymmetricDehomogenize/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.SymmetricDehomogenize.UnitScaling

/-!
# Dehomogenization of a symmetric algebra and restriction of the test scheme

Let `g : X ⟶ T` be a morphism of schemes, `F` a sheaf of modules on `T` and `κ : F ⟶ g_*𝒪_X` a
morphism. Let `h : X' ⟶ X` and `g' = h ≫ g`. The restriction of functions along `h` is a morphism
`g_*𝒪_X ⟶ g'_*𝒪_{X'}`, and `κ` followed by it is a morphism `κ'`. The ring homomorphisms that
`DCAG.SymmetricDehomogenize.dehomogenize` attaches to `κ` and `κ'` are compatible with restriction,
by the uniqueness of homomorphisms out of the symmetric algebra.

## Main definitions

* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.pushforwardUnitRes`: the restriction of functions
  `g_*𝒪_X ⟶ g'_*𝒪_{X'}`.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.resAppLE`: the map `Γ(X, g⁻¹S) ⟶ Γ(X', g'⁻¹S)` on
  sections.
* `DCAG.AlgebraicGeometry.ProjF1Dehomogenization.pushforwardUnitResScale`: the restriction as a
  homomorphism of graded algebras.

## Main results

* `DCAG.SymmetricDehomogenize.gradedHom_comp_pushforwardUnitRes`: the homomorphism of graded
  algebras of `κ'` is that of `κ` followed by restriction.
* `DCAG.SymmetricDehomogenize.dehomogenize_comp_resRingHom`: the comparison of the two ring
  homomorphisms.

## References

* [Stacks Project, Tag 0B3V](https://stacks.math.columbia.edu/tag/0B3V)
* [Stacks Project, Tag 01NA](https://stacks.math.columbia.edu/tag/01NA)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open AlgebraicGeometry.Scheme.Modules
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.SymGraded

universe u

namespace DCAG.AlgebraicGeometry.ProjF1Dehomogenization

variable {X X' T : Scheme.{u}} (g : X ⟶ T) (h : X' ⟶ X)

/-- The restriction of functions along `h`, as a morphism `g_*𝒪_X ⟶ g'_*𝒪_{X'}` of sheaves of
modules on `T`, for `g' = h ≫ g`. -/
def pushforwardUnitRes {g' : X' ⟶ T} (hg : h ≫ g = g') :
    pushforwardUnit g ⟶ pushforwardUnit g' :=
  (Scheme.Modules.pushforward g).map
      ((pushforwardUnit h).unitHomEquiv.symm (pushforwardUnitOne h)) ≫
    (Scheme.Modules.pushforwardComp h g).hom.app (SheafOfModules.unit X'.ringCatSheaf) ≫
    (Scheme.Modules.pushforwardCongr hg).hom.app (SheafOfModules.unit X'.ringCatSheaf)

/-- The inverse image of an open of `T` under `g' = h ≫ g` is the inverse image under `h` of its
inverse image under `g`. -/
theorem preimage_eq_of_comp {g' : X' ⟶ T} (hg : h ≫ g = g') (S : T.Opens) :
    g' ⁻¹ᵁ S = h ⁻¹ᵁ (g ⁻¹ᵁ S) :=
  hg ▸ rfl

/-- For opens `U' ≤ U` of `T`, the inverse image of `U'` under `g' = h ≫ g` lies in the inverse
image under `h` of that of `U` under `g`. -/
theorem preimage_le_preimage_of_comp {g' : X' ⟶ T} (hg : h ≫ g = g') {U U' : T.Opens}
    (hU : U' ≤ U) : g' ⁻¹ᵁ U' ≤ h ⁻¹ᵁ (g ⁻¹ᵁ U) :=
  (preimage_eq_of_comp g h hg U').le.trans fun _ hx ↦ hU hx

/-- The restriction of functions along `h` from the inverse image of `S` under `g` to that under
`g'`. -/
def resAppLE {g' : X' ⟶ T} (hg : h ≫ g = g') (S : T.Opens) :
    Γ(X, g ⁻¹ᵁ S) ⟶ Γ(X', g' ⁻¹ᵁ S) :=
  h.appLE (g ⁻¹ᵁ S) (g' ⁻¹ᵁ S) (preimage_eq_of_comp g h hg S).le

/-- On the sections over `S`, `pushforwardUnitRes` is `resAppLE`. -/
theorem ofPushforwardUnit_pushforwardUnitRes_app {g' : X' ⟶ T} (hg : h ≫ g = g')
    (S : T.Opensᵒᵖ) (x : (pushforwardUnit g).val.obj S) :
    ofPushforwardUnit g' ((pushforwardUnitRes g h hg).val.app S x) =
      (resAppLE g h hg S.unop).hom (ofPushforwardUnit g x) := by
  subst hg
  exact congrArg (X'.presheaf.map (homOfLE (le_refl ((h ≫ g) ⁻¹ᵁ S.unop))).op).hom
    (ofPushforwardUnit_smul_of_eq_one h (g ⁻¹ᵁ S.unop) x _ rfl)

/-- Restriction along `h` is multiplicative. -/
theorem ofPushforwardUnit_pushforwardUnitRes_mul {g' : X' ⟶ T} (hg : h ≫ g = g')
    (S : T.Opensᵒᵖ) (x y : (pushforwardUnit g).val.obj S) :
    ofPushforwardUnit g'
        ((pushforwardUnitRes g h hg).val.app S ((pushforwardUnitMul g).app S x y)) =
      ofPushforwardUnit g' ((pushforwardUnitMul g').app S
        ((pushforwardUnitRes g h hg).val.app S x)
        ((pushforwardUnitRes g h hg).val.app S y)) := by
  rw [ofPushforwardUnit_pushforwardUnitRes_app, ofPushforwardUnit_pushforwardUnitMul_app,
    ofPushforwardUnit_pushforwardUnitMul_app, ofPushforwardUnit_pushforwardUnitRes_app,
    ofPushforwardUnit_pushforwardUnitRes_app]
  exact map_mul _ _ _

/-- Restriction carries the unit section to the unit section. -/
theorem ofPushforwardUnit_pushforwardUnitRes_one {g' : X' ⟶ T} (hg : h ≫ g = g')
    (S : T.Opensᵒᵖ) :
    ofPushforwardUnit g'
        ((pushforwardUnitRes g h hg).val.app S ((pushforwardUnitOne g).eval S)) =
      ofPushforwardUnit g' ((pushforwardUnitOne g').eval S) := by
  rw [ofPushforwardUnit_pushforwardUnitRes_app, ofPushforwardUnit_pushforwardUnitOne_eval,
    ofPushforwardUnit_pushforwardUnitOne_eval]
  exact map_one _

/-- Restriction along `h`, as a unital homomorphism of the graded algebras `g_*𝒪_X` and
`g'_*𝒪_{X'}`. -/
def pushforwardUnitResScale {g' : X' ⟶ T} (hg : h ≫ g = g') :
    SheafOfModules.GradedAlgebra.UnitalHom (pushforwardUnitGradedAlgebra g)
      (pushforwardUnitGradedAlgebra g') where
  app _ := pushforwardUnitRes g h hg
  map_mul _ _ S x y :=
    ofPushforwardUnit_injective g' (ofPushforwardUnit_pushforwardUnitRes_mul g h hg S x y)
  map_one S :=
    ofPushforwardUnit_injective g' (ofPushforwardUnit_pushforwardUnitRes_one g h hg S)

/-- In every degree, `pushforwardUnitResScale g h hg` is the restriction
`pushforwardUnitRes g h hg`. -/
@[simp]
theorem pushforwardUnitResScale_app {g' : X' ⟶ T} (hg : h ≫ g = g') (n : ℤ) :
    (pushforwardUnitResScale g h hg).app n = pushforwardUnitRes g h hg :=
  rfl

end DCAG.AlgebraicGeometry.ProjF1Dehomogenization

namespace DCAG.SymmetricDehomogenize

open DCAG.AlgebraicGeometry.ProjF1Dehomogenization

variable {X X' T : Scheme.{u}} (g : X ⟶ T) (h : X' ⟶ X)

/-- If `κ'` is `κ` followed by restriction, the homomorphism of graded algebras of `κ'` is that of
`κ` followed by restriction. -/
theorem gradedHom_comp_pushforwardUnitRes {g' : X' ⟶ T} (hg : h ≫ g = g')
    (F : T.Modules) (κ : F ⟶ pushforwardUnit g) (κ' : F ⟶ pushforwardUnit g')
    (hκ : κ ≫ pushforwardUnitRes g h hg = κ') :
    gradedHom g' F κ' = (gradedHom g F κ).comp (pushforwardUnitResScale g h hg) :=
  ((isSymmetricAlgebra_symmetricAlgebra T F).isUniversal.desc_unique
    (pushforwardUnitGradedAlgebra g') _ (pairwiseCommutes_pushforwardUnit g' F _)
    (((Category.assoc _ _ _).symm.trans
      (congrArg (· ≫ pushforwardUnitRes g h hg) (gradedHom_degree_one g F κ))).trans hκ)).symm

/-- The value of the homomorphism of `κ'` on the restriction of a section of degree `n` is the
restriction of the value of the homomorphism of `κ`. -/
theorem ofPushforwardUnit_gradedHom_app_res {g' : X' ⟶ T} (hg : h ≫ g = g')
    (F : T.Modules) (κ : F ⟶ pushforwardUnit g) (κ' : F ⟶ pushforwardUnit g')
    (hκ : κ ≫ pushforwardUnitRes g h hg = κ')
    {U U' : T.Opens} (hU : U' ≤ U) (n : ℤ)
    (y : ((Scheme.Modules.symmetricAlgebra T F).piece n).val.obj (op U)) :
    ofPushforwardUnit g' (((gradedHom g' F κ').app n).val.app (op U')
        (((Scheme.Modules.symmetricAlgebra T F).piece n).val.map (homOfLE hU).op y)) =
      (h.appLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ U') (preimage_le_preimage_of_comp g h hg hU)).hom
        (ofPushforwardUnit g (((gradedHom g F κ).app n).val.app (op U) y)) := by
  refine Eq.trans (congrArg (fun Θ : SheafOfModules.GradedAlgebra.UnitalHom
      (Scheme.Modules.symmetricAlgebra T F) (pushforwardUnitGradedAlgebra g') =>
      ofPushforwardUnit g' ((Θ.app n).val.app (op U')
        (((Scheme.Modules.symmetricAlgebra T F).piece n).val.map (homOfLE hU).op y)))
      (gradedHom_comp_pushforwardUnitRes g h hg F κ κ' hκ)) ?_
  refine Eq.trans (ofPushforwardUnit_pushforwardUnitRes_app g h hg (op U')
    (((gradedHom g F κ).app n).val.app (op U')
      (((Scheme.Modules.symmetricAlgebra T F).piece n).val.map (homOfLE hU).op y))) ?_
  refine Eq.trans (congrArg (fun z ↦ (resAppLE g h hg U').hom (ofPushforwardUnit g z))
    (PresheafOfModules.naturality_apply ((gradedHom g F κ).app n).val (homOfLE hU).op y)) ?_
  exact congrArg (fun φ : Γ(X, g ⁻¹ᵁ U) ⟶ Γ(X', g' ⁻¹ᵁ U') ↦
      φ.hom (ofPushforwardUnit g (((gradedHom g F κ).app n).val.app (op U) y)))
    (Scheme.Hom.map_appLE h (preimage_eq_of_comp g h hg U').le
      (homOfLE (fun _ hx ↦ hU hx) : (g ⁻¹ᵁ U') ⟶ (g ⁻¹ᵁ U)).op)

/-- Let `κ'` be `κ` followed by restriction, `U' ≤ U` opens of `T`, and `φ`, `φ'` ring homomorphisms
out of `Γ(X, g⁻¹U)` and `Γ(X', g'⁻¹U')` such that `ψ ∘ φ` is restriction followed by `φ'`. Then the
ring homomorphism of `κ` and `φ` followed by `ψ` is the restriction of sections of `Sym F` followed
by the ring homomorphism of `κ'` and `φ'`. -/
theorem dehomogenize_comp_resRingHom {g' : X' ⟶ T} (hg : h ≫ g = g')
    (F : T.Modules) (hqc : IsQuasicoherentPieces F)
    (κ : F ⟶ pushforwardUnit g) (κ' : F ⟶ pushforwardUnit g')
    (hκ : κ ≫ pushforwardUnitRes g h hg = κ')
    {U U' : T.Opens} (hU : U' ≤ U) {B B' : Type u} [CommRing B] [CommRing B']
    (φ : X.ringCatSheaf.obj.obj (op (g ⁻¹ᵁ U)) →+* B)
    (φ' : X'.ringCatSheaf.obj.obj (op (g' ⁻¹ᵁ U')) →+* B') (ψ : B →+* B')
    (hψ : ∀ z, ψ (φ z) =
      φ' ((h.appLE (g ⁻¹ᵁ U) (g' ⁻¹ᵁ U')
        (preimage_le_preimage_of_comp g h hg hU)).hom z)) :
    ψ.comp (dehomogenize g F κ U φ hqc) =
      (dehomogenize g' F κ' U' φ' hqc).comp
        ((schemeSheafGradedAlgebra F hqc).resRingHom hU) := by
  refine DFunLike.ext _ _ fun x ↦ ?_
  induction x using DirectSum.induction_on with
  | zero => rw [map_zero, map_zero]
  | add a b ha hb => rw [map_add, map_add, ha, hb]
  | of n y =>
    rw [RingHom.comp_apply, RingHom.comp_apply, dehomogenize_of,
      (schemeSheafGradedAlgebra F hqc).resRingHom_of hU, dehomogenize_of]
    exact (hψ _).trans
      (congrArg φ' (ofPushforwardUnit_gradedHom_app_res g h hg F κ κ' hκ hU (n : ℤ) y).symm)

end DCAG.SymmetricDehomogenize

end
