/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/RelativeProjRepresentsBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartBaseChangeAgreement
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.RelativeProjRepresents
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjInvertibleMorphism.ClauseTwoRepresenting
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.UnionBaseChangeTransport

/-!
# Base change and isomorphisms of relative `Proj` in terms of points

Let `g : S' ⟶ S` be a morphism of schemes and `𝒜` a quasi-coherent graded algebra on `S`. The
relative `Proj` of `𝒜` and of `g^*𝒜` represent functors of classes of quadruples. The base-change
morphism sends a point to the class of the corresponding quadruple for `𝒜`. An isomorphism of graded
algebras gives an isomorphism of the functors and therefore of the relative `Proj`.

## Main definitions

* `AlgebraicGeometry.Scheme.QcExtension.mapIso`: an isomorphism of functors on schemes extended from
  quasi-compact schemes.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.relativeProjCongr`: the isomorphism of relative
  `Proj` given by an isomorphism of graded algebras.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.classifyingMorphism_baseChangeUp`: the base-change
  morphism and the morphisms given by elements of `F`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.homEquiv_comp_baseChangeHom_val`: the base-change
  morphism on points.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.homEquiv_comp_relativeProjCongr_val`: the
  isomorphism of relative `Proj` on points.

## References

* [Stacks Project, Tag 01NT](https://stacks.math.columbia.edu/tag/01NT)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01O3](https://stacks.math.columbia.edu/tag/01O3)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S S' : Scheme.{u}} (A : SheafGradedAlgebra S) (g : S' ⟶ S)

/-! ### The base-change morphism and elements of `F` -/

/-- The equality of `Fd.homDegreeOpen_baseChangeUp` on the inverse image of an affine open `U'` of
`S'` that maps into an affine open `U` of `S`. -/
private theorem Fd.ι_homDegreeOpen_baseChangeUp {k : ℕ} (hk : 0 < k) {W : Scheme.{u}}
    (ξ' : Fd (situationAlgebra (A.pullback g)) (k : ℤ) W) {U : S.Opens} (hU : IsAffineOpen U)
    {U' : S'.Opens} (hU' : IsAffineOpen U') (hle : U' ≤ g ⁻¹ᵁ U) :
    (ξ'.1 ⁻¹ᵁ U').ι ≫ Fd.homDegreeOpen A (relativeProj A) hk
          (Fd.baseChangeUp g (situationAlgebra A) (k : ℤ) ξ') ≫ ((relativeProj A).degreeOpen k).ι
      = (ξ'.1 ⁻¹ᵁ U').ι ≫ Fd.homDegreeOpen (A.pullback g) (relativeProj (A.pullback g)) hk ξ'
          ≫ ((relativeProj (A.pullback g)).degreeOpen k).ι
          ≫ RelativeProjBaseChangeTwist.baseChangeHom A g := by
  set f' := ξ'.1
  set ξ := Fd.baseChangeUp g (situationAlgebra A) (k : ℤ) ξ'
  set j := (f' ⁻¹ᵁ U').ι
  have hle' : f' ⁻¹ᵁ U' ≤ ξ.1 ⁻¹ᵁ U := fun y hy ↦ hle hy
  set j₁ := W.homOfLE hle'
  have hjj : j₁ ≫ (ξ.1 ⁻¹ᵁ U).ι = j := Scheme.homOfLE_ι _ _
  obtain ⟨η', hη'⟩ := Fd.exists_chartClassInv_eq (A.pullback g) U'
    (Fd.pullback j ξ') (f' ∣_ U') (by rw [Fd.pullback_fst]; exact morphismRestrict_ι _ U')
  obtain ⟨η, hη⟩ := Fd.exists_chartClassInv_eq A U
    (Fd.pullback (ξ.1 ⁻¹ᵁ U).ι ξ) (ξ.1 ∣_ U) (by rw [Fd.pullback_fst]; exact morphismRestrict_ι _ U)
  have hcl : Fd.baseChangeUp g (situationAlgebra A) (k : ℤ)
      (Fd.chartClassInv (A.pullback g) U' η') = Fd.chartClassInv A U (Fd.pullback j₁ η) := by
    rw [hη', Fd.chartClassInv_pullback, hη, ← Fd.pullback_comp, hjj]
    exact Fd.baseChangeUp_pullback g (situationAlgebra A) (k : ℤ) j ξ'
  calc j ≫ Fd.homDegreeOpen A (relativeProj A) hk ξ ≫ ((relativeProj A).degreeOpen k).ι
      = j₁ ≫ Fd.chartHom A U (relativeProj A) hU hk _ η := by
        rw [← hjj, Category.assoc, Fd.ι_homDegreeOpen A (relativeProj A) hk ξ U hU η hη]
    _ = Fd.chartHom (A.pullback g) U' (relativeProj (A.pullback g)) hU' hk _ η'
          ≫ RelativeProjBaseChangeTwist.baseChangeHom A g :=
        (Fd.chartHom_pullback A U (relativeProj A) hU hk j₁ η).symm.trans
          (Fd.chartHom_comp_baseChangeHom A g ⟨U, hU⟩ ⟨U', hU'⟩ hle hk η' (Fd.pullback j₁ η)
            hcl).symm
    _ = j ≫ Fd.homDegreeOpen (A.pullback g) (relativeProj (A.pullback g)) hk ξ'
          ≫ ((relativeProj (A.pullback g)).degreeOpen k).ι
          ≫ RelativeProjBaseChangeTwist.baseChangeHom A g := by
        rw [← Fd.ι_homDegreeOpen (A.pullback g) (relativeProj (A.pullback g)) hk ξ' U' hU' η' hη']
        exact (Category.assoc _ _ _).trans (congrArg (fun z ↦ j ≫ z) (Category.assoc _ _ _))

/-- Let an element of `F_d(W)` for `g^*𝒜` be given. The morphism from `W` to the relative `Proj` of
`𝒜` given by the corresponding element for `𝒜` is the composite of the morphism to that of `g^*𝒜`
with the base-change morphism. -/
theorem Fd.homDegreeOpen_baseChangeUp {k : ℕ} (hk : 0 < k) {W : Scheme.{u}}
    (ξ' : Fd (situationAlgebra (A.pullback g)) (k : ℤ) W) :
    Fd.homDegreeOpen A (relativeProj A) hk (Fd.baseChangeUp g (situationAlgebra A) (k : ℤ) ξ')
        ≫ ((relativeProj A).degreeOpen k).ι
      = Fd.homDegreeOpen (A.pullback g) (relativeProj (A.pullback g)) hk ξ'
          ≫ ((relativeProj (A.pullback g)).degreeOpen k).ι
          ≫ RelativeProjBaseChangeTwist.baseChangeHom A g := by
  refine Scheme.hom_ext_of_forall _ _ fun x ↦ ?_
  obtain ⟨U, hU, hxU, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := ⊤) (x := g.base (ξ'.1.base x)) trivial
  obtain ⟨U', hU', hxU', hle⟩ :=
    exists_isAffineOpen_mem_and_subset (U := g ⁻¹ᵁ U) (x := ξ'.1.base x) hxU
  exact ⟨ξ'.1 ⁻¹ᵁ U', hxU', Fd.ι_homDegreeOpen_baseChangeUp A g hk ξ' hU hU' hle⟩

open DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism in
/-- Let an element of `F(W)` for `g^*𝒜` be given. The morphism from `W` to the relative `Proj` of
`𝒜` given by the corresponding element for `𝒜` is the composite of the morphism to that of `g^*𝒜`
with the base-change morphism. -/
theorem classifyingMorphism_baseChangeUp {W : Scheme.{u}}
    (ξ' : F (situationAlgebra (A.pullback g)) W) :
    F.classifyingMorphism A (F.baseChangeUp g (situationAlgebra A) ξ') =
      F.classifyingMorphism (A.pullback g) ξ' ≫ RelativeProjBaseChangeTwist.baseChangeHom A g := by
  obtain ⟨d, hd, Q, hQ⟩ := F.exists_quadruple ξ'
  rw [← hQ]
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hd.le
  have hk : 0 < k := by exact_mod_cast hd
  have e1 := F.classifyingMorphism_mk A hk
    (Q.baseChangeUp g ξ'.1 (situationAlgebra A) (k : ℤ))
  have e2 := F.classifyingMorphism_mk (A.pullback g) hk Q
  rw [canonicalIso_relativeProj, Iso.refl_inv] at e1 e2
  refine e1.trans ?_
  rw [e2]
  simp only [Category.comp_id, Category.assoc]
  exact Fd.homDegreeOpen_baseChangeUp A g hk (Fd.mk ξ'.1 Q)

/-! ### The point of a morphism -/

section Represent

variable {Y : Scheme.{u}} (B : SheafGradedAlgebra Y)

/-- The point of a morphism `m` on a quasi-compact scheme `W` over `T` is the point of the composite
`W ⟶ T ⟶ Proj` at the identity of `W`. -/
theorem homEquiv_val_eq {T : Scheme.{u}} (m : T ⟶ (relativeProj B).scheme) (W : Scheme.{u})
    (hW : CompactSpace W) (w : W ⟶ T) :
    ((relativeProjRepresentableByFunctor B).homEquiv m).val W hW w =
      ((relativeProjRepresentableByFunctor B).homEquiv (w ≫ m)).val W hW (𝟙 W) :=
  congr($((relativeProjRepresentableByFunctor B).homEquiv_comp w m).val W hW (𝟙 W)).symm

open DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism in
/-- A morphism from a quasi-compact scheme to the relative `Proj` is the one given by its point. -/
theorem classifyingMorphism_homEquiv_val {W : Scheme.{u}} (hW : CompactSpace W)
    (m : W ⟶ (relativeProj B).scheme) :
    F.classifyingMorphism B
        (((relativeProjRepresentableByFunctor B).homEquiv m).val W hW (𝟙 W)) = m := by
  have h : F.toLim B (((relativeProjRepresentableByFunctor B).homEquiv m).val W hW
      (𝟙 W)) = (relativeProjRepresentableByFunctor B).homEquiv m :=
    (F.limEquiv (situationAlgebra B) W hW).symm_apply_apply
      ((relativeProjRepresentableByFunctor B).homEquiv m)
  exact (congrArg (relativeProjRepresentableByFunctor B).homEquiv.symm h).trans
    (Equiv.symm_apply_apply _ m)

open DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism in
/-- The point of the morphism given by an element of `F(W)` is this element. -/
theorem homEquiv_classifyingMorphism {W : Scheme.{u}} (ζ : F (situationAlgebra B) W) :
    (relativeProjRepresentableByFunctor B).homEquiv (F.classifyingMorphism B ζ) =
      F.toLim B ζ :=
  Equiv.apply_symm_apply _ _

end Represent

open DCAG.AlgebraicGeometry.RelativeProjInvertibleMorphism in
/-- Let `k` be a morphism from `T` to the relative `Proj` of `g^*𝒜`. On every quasi-compact scheme
over `T`, the point of the composite of `k` with the base-change morphism is the element for `𝒜`
that corresponds to the point of `k`. -/
theorem homEquiv_comp_baseChangeHom_val {T : Scheme.{u}}
    (k : T ⟶ (relativeProj (A.pullback g)).scheme) (W : Scheme.{u}) (hW : CompactSpace W)
    (w : W ⟶ T) :
    ((relativeProjRepresentableByFunctor A).homEquiv
        (k ≫ RelativeProjBaseChangeTwist.baseChangeHom A g)).val W hW w =
      F.baseChangeUp g (situationAlgebra A)
        (((relativeProjRepresentableByFunctor (A.pullback g)).homEquiv k).val W hW w)
    := by
  rw [homEquiv_val_eq, homEquiv_val_eq (A.pullback g)]
  set ζ' := ((relativeProjRepresentableByFunctor (A.pullback g)).homEquiv
    (w ≫ k)).val W hW (𝟙 W)
  have hcl : F.classifyingMorphism A (F.baseChangeUp g (situationAlgebra A) ζ') =
      w ≫ k ≫ RelativeProjBaseChangeTwist.baseChangeHom A g :=
    (classifyingMorphism_baseChangeUp A g ζ').trans (by
      rw [classifyingMorphism_homEquiv_val (A.pullback g) hW (w ≫ k), Category.assoc])
  rw [← hcl, homEquiv_classifyingMorphism]
  exact F.pullback_id _

/-! ### Isomorphisms of algebras -/

/-- The isomorphism of the extensions to all schemes of two isomorphic functors on quasi-compact
schemes. -/
def _root_.AlgebraicGeometry.Scheme.QcExtension.mapIso {Φ Ψ : Scheme.{u}ᵒᵖ ⥤ Type (u + 1)}
    (e : Φ ≅ Ψ) : Scheme.QcExtension.functor Φ ≅ Scheme.QcExtension.functor Ψ :=
  NatIso.ofComponents (fun T ↦ Equiv.toIso
    { toFun := fun s ↦
        { val := fun W hW w ↦ e.hom.app (op W) (s.val W hW w)
          compat := fun W W' hW hW' h w ↦ by
            rw [← s.compat W W' hW hW' h w]
            exact (NatTrans.naturality_apply e.hom h.op _).symm }
      invFun := fun s ↦
        { val := fun W hW w ↦ e.inv.app (op W) (s.val W hW w)
          compat := fun W W' hW hW' h w ↦ by
            rw [← s.compat W W' hW hW' h w]
            exact (NatTrans.naturality_apply e.inv h.op _).symm }
      left_inv := fun s ↦ Scheme.QcExtension.ext (funext fun W ↦ funext fun hW ↦ funext fun w ↦
        congrArg (fun α ↦ α.app (op W) (s.val W hW w)) e.hom_inv_id)
      right_inv := fun s ↦ Scheme.QcExtension.ext (funext fun W ↦ funext fun hW ↦ funext fun w ↦
        congrArg (fun α ↦ α.app (op W) (s.val W hW w)) e.inv_hom_id) })
    (fun {_ _} _ ↦ rfl)

section Congr

variable {Y : Scheme.{u}} {A₁ A₂ : SheafGradedAlgebra Y}
  (Φ : SheafOfModules.GradedAlgebra.UnitalHom (situationAlgebra A₁) (situationAlgebra A₂))
  (hΦ : ∀ n : ℤ, IsIso (Φ.app n))

/-- The isomorphism of the functors `F` for two graded algebras given by an isomorphism of the
algebras. -/
def limFunctorIso : F.limFunctor (situationAlgebra A₁) ≅ F.limFunctor (situationAlgebra A₂) :=
  Scheme.QcExtension.mapIso
    (F.algebraTransportIso (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ))

/-- The isomorphism of the relative `Proj` of `𝒜₁` with that of `𝒜₂` given by an isomorphism
`𝒜₁ ⟶ 𝒜₂` of graded algebras. -/
def relativeProjCongr : (relativeProj A₁).scheme ≅ (relativeProj A₂).scheme :=
  ((relativeProjRepresentableByFunctor A₁).ofIso
    (limFunctorIso Φ hΦ)).uniqueUpToIso (relativeProjRepresentableByFunctor A₂)

/-- The point of the composite of a morphism `k` with the isomorphism of relative `Proj` is the
image of the point of `k` under the isomorphism of the functors. -/
theorem homEquiv_comp_relativeProjCongr {T : Scheme.{u}} (k : T ⟶ (relativeProj A₁).scheme) :
    (relativeProjRepresentableByFunctor A₂).homEquiv
        (k ≫ (relativeProjCongr Φ hΦ).hom) =
      (limFunctorIso Φ hΦ).hom.app (op T)
        ((relativeProjRepresentableByFunctor A₁).homEquiv k) := by
  have hhom : (relativeProjCongr Φ hΦ).hom =
      (relativeProjRepresentableByFunctor A₂).homEquiv.symm
        ((limFunctorIso Φ hΦ).hom.app _
          ((relativeProjRepresentableByFunctor A₁).homEquiv (𝟙 _))) := rfl
  rw [Functor.RepresentableBy.homEquiv_comp, hhom, Equiv.apply_symm_apply,
    ← NatTrans.naturality_apply, ← Functor.RepresentableBy.homEquiv_comp, Category.comp_id]

/-- On a quasi-compact scheme `W` over `T`, the point of the composite of `k` with the isomorphism
of relative `Proj` is the transport of the point of `k` along the inverse of `Φ`. -/
theorem homEquiv_comp_relativeProjCongr_val {T : Scheme.{u}} (k : T ⟶ (relativeProj A₁).scheme)
    (W : Scheme.{u}) (hW : CompactSpace W) (w : W ⟶ T) :
    ((relativeProjRepresentableByFunctor A₂).homEquiv
        (k ≫ (relativeProjCongr Φ hΦ).hom)).val W hW w =
      F.algebraTransport (unitalHomInverse Φ hΦ) (isIso_unitalHomInverse_app Φ hΦ)
        (((relativeProjRepresentableByFunctor A₁).homEquiv k).val W hW w) :=
  congr($(homEquiv_comp_relativeProjCongr Φ hΦ k).val W hW w)

end Congr

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
