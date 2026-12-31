/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BoundedAffineAlgebraFullness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.MeromorphicAffineOpenSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.BoundedAffineAlgebraFaithful
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AlgebraHomPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange

/-!
# The direct image algebra is full on affine morphisms

Let `Y` be representable over an algebraic space `X` and let `Z` be affine over `X`.  A morphism
from the direct image algebra of `Z` to that of `Y` comes from a morphism from `Y` to `Z` over `X`.

## Main results

* `AlgebraicGeometry.Space.sheafHom_eq_of_affineChart`: a morphism of sheaves of rings on the small
  étale site is determined by its values on the affine étale charts.
* `AlgebraicGeometry.Space.exists_overHom_of_algebraHom`: a morphism of direct image algebras gives
  a morphism over `X`.
* `AlgebraicGeometry.Space.pushforwardAlgebraMap_eq_of_affineChartHom`: the map of direct image
  algebras of that morphism is the given one.

## References

* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of sheaves of commutative rings on the small étale site of an algebraic space is
determined by its values on the affine étale charts. -/
theorem sheafHom_eq_of_affineChart {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {A C : Sheaf (SmallEtale.topology B S hS F) CommRingCat.{u}} {ψ φ : A ⟶ C}
    (h : ∀ V : SmallEtale B S hS F,
      IsAffineOver B S hS ((SmallEtale.toOver B S hS F).obj V) →
        ψ.hom.app (op V) = φ.hom.app (op V)) :
    ψ = φ := by
  refine Sheaf.hom_ext (NatTrans.ext (funext fun Vop ↦ ?_))
  obtain ⟨V⟩ := Vop
  refine ConcreteCategory.hom_ext _ _ fun r ↦ ?_
  refine eq_of_openChart_restriction_eq_commRingCat B S hS F C.obj C.property V fun O hO ↦ ?_
  have hψ := ConcreteCategory.congr_hom
    (ψ.hom.naturality (openChartInclusion B S hS F V O).op) r
  have hφ := ConcreteCategory.congr_hom
    (φ.hom.naturality (openChartInclusion B S hS F V O).op) r
  rw [CommRingCat.comp_apply, CommRingCat.comp_apply] at hψ hφ
  rw [← hψ, ← hφ, h (openChart B S hS F V O) hO]

/-! ### The covering sieve of a point -/

variable {X : AlgebraicSpaces B S hS} {Y : Over X}

/-- For a point `y` of `Y` with values in `T`, the sieve of the arrows to `T` along which `y` lifts
to the base change $Y \times_X V$ for some affine étale chart `V` of `X`. -/
private def affineChartLiftSieve (hY : yoneda.relativelyRepresentable Y.hom.hom)
    {T : BigFppfOver B S hS} (y : Y.left.1.obj (op T)) : Sieve T where
  arrows := fun T' h ↦
    ∃ Vc : (V : SmallEtale B S hS X.1) × (T' ⟶ hY.pullback V.1.hom),
      IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj Vc.1) ∧
        yoneda.map Vc.2 ≫ hY.fst Vc.1.1.hom = yoneda.map h ≫ yonedaEquiv.symm y
  downward_closed := by
    rintro T' T'' h ⟨⟨V, c⟩, hV, hc⟩ k
    refine ⟨⟨V, k ≫ c⟩, hV, ?_⟩
    rw [yoneda.map_comp, Category.assoc, hc, yoneda.map_comp, Category.assoc]

/-- The sieve of the arrows along which a point of `Y` lifts to an affine chart is a covering. -/
private theorem affineChartLiftSieve_mem (hY : yoneda.relativelyRepresentable Y.hom.hom)
    {T : BigFppfOver B S hS} (y : Y.left.1.obj (op T)) :
    affineChartLiftSieve B S hS hY y ∈ BigFppfOver.topology B S hS T := by
  refine (BigFppfOver.topology B S hS).superset_covering ?_
    (generate_affineChartPresieve_mem B S hS X (Y.hom.hom.app (op T) y))
  rintro T' h ⟨T'', e₁, e₂, ⟨-, W, hW, g, heq⟩, rfl⟩
  have hcone : (yoneda.map (e₁ ≫ e₂) ≫ yonedaEquiv.symm y) ≫ Y.hom.hom =
      yoneda.map (e₁ ≫ g) ≫ W.1.hom := by
    rw [Category.assoc, yonedaEquiv_symm_naturality_right,
      yonedaEquiv_symm_naturality_left, op_comp, Functor.map_comp_apply, heq,
      ← Functor.map_comp_apply, ← op_comp,
      ← yonedaEquiv_symm_naturality_left, Equiv.symm_apply_apply]
  exact ⟨⟨W, hY.lift _ (e₁ ≫ g) hcone⟩, hW, hY.lift_fst _ _ hcone⟩

/-! ### The local points of `Z` -/

/-- A morphism $Y \times_X V \to Z \times_X V$ is a chart morphism of a morphism `φ` of direct image
algebras if its pullback of regular functions is the value of `φ` at `V`. -/
private abbrev IsChartHom {Z : AffineOver B S hS X} {hY : yoneda.relativelyRepresentable Y.hom.hom}
    {hZ : yoneda.relativelyRepresentable Z.obj.hom.hom}
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y) {V : SmallEtale B S hS X.1}
    (m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom) : Prop :=
  ((BigFppfOver.toScheme B S hS).map m).appTop =
    (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V).inv ≫
      φ.right.hom.app (op V) ≫ (pushforwardAlgebraSectionsIso B S hS Y hY V).hom

/-- The local points of `Z` that the morphisms `m₀ V` give for a point of `Y`: on each arrow of the
covering sieve, a lift of the point to $Y \times_X V$ is chosen and mapped to `Z`. -/
private def affineChartLocalFamily (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (m₀ : ∀ V : SmallEtale B S hS X.1,
      IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V) →
        (hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom))
    {T : BigFppfOver B S hS} (y : Y.left.1.obj (op T)) :
    Presieve.FamilyOfElements Z.obj.left.1 (affineChartLiftSieve B S hS hY y).arrows :=
  fun _T' _h hh ↦ yonedaEquiv (yoneda.map hh.choose.2 ≫
    yoneda.map (m₀ hh.choose.1 hh.choose_spec.1) ≫ hZ.fst hh.choose.1.1.hom)

/-- The local points do not depend on the choice of the affine chart, the lift and the chart
morphism of `φ`. -/
private theorem affineChartLocalFamily_eq (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    (m₀ : ∀ V : SmallEtale B S hS X.1,
      IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V) →
        (hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom))
    (hm₀ : ∀ (V : SmallEtale B S hS X.1)
      (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V)),
      IsChartHom B S hS φ (m₀ V hV))
    {T : BigFppfOver B S hS} (y : Y.left.1.obj (op T)) {T' : BigFppfOver B S hS} (h : T' ⟶ T)
    (hh : (affineChartLiftSieve B S hS hY y).arrows h)
    {V : SmallEtale B S hS X.1}
    (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V))
    (m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom)
    (hm : IsChartHom B S hS φ m)
    (c : T' ⟶ hY.pullback V.1.hom)
    (hc : yoneda.map c ≫ hY.fst V.1.hom = yoneda.map h ≫ yonedaEquiv.symm y) :
    affineChartLocalFamily B S hS Z hY hZ m₀ y h hh =
      yonedaEquiv (yoneda.map c ≫ yoneda.map m ≫ hZ.fst V.1.hom) :=
  congrArg yonedaEquiv (chartPoint_eq B S hS Z hY hZ φ hh.choose_spec.1 hV
    (m₀ hh.choose.1 hh.choose_spec.1) (hm₀ hh.choose.1 hh.choose_spec.1) m hm
    hh.choose.2 c (hh.choose_spec.2.trans hc.symm))

/-- The local points form a compatible family. -/
private theorem affineChartLocalFamily_compatible (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    (m₀ : ∀ V : SmallEtale B S hS X.1,
      IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V) →
        (hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom))
    (hm₀ : ∀ (V : SmallEtale B S hS X.1)
      (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V)),
      IsChartHom B S hS φ (m₀ V hV))
    {T : BigFppfOver B S hS} (y : Y.left.1.obj (op T)) :
    (affineChartLocalFamily B S hS Z hY hZ m₀ y).Compatible := by
  intro T₁ T₂ T₃ g₁ g₂ f₁ f₂ h₁ h₂ hcomm
  obtain ⟨⟨V₁, c₁⟩, hV₁, hc₁⟩ := id h₁
  obtain ⟨⟨V₂, c₂⟩, hV₂, hc₂⟩ := id h₂
  rw [affineChartLocalFamily_eq B S hS Z hY hZ φ m₀ hm₀ y f₁ h₁ hV₁ (m₀ V₁ hV₁) (hm₀ V₁ hV₁)
      c₁ hc₁,
    affineChartLocalFamily_eq B S hS Z hY hZ φ m₀ hm₀ y f₂ h₂ hV₂ (m₀ V₂ hV₂) (hm₀ V₂ hV₂)
      c₂ hc₂,
    yonedaEquiv_naturality, yonedaEquiv_naturality]
  refine congrArg yonedaEquiv ?_
  rw [← Category.assoc (yoneda.map g₁), ← Category.assoc (yoneda.map g₂),
    ← yoneda.map_comp, ← yoneda.map_comp]
  refine chartPoint_eq B S hS Z hY hZ φ hV₁ hV₂ (m₀ V₁ hV₁) (hm₀ V₁ hV₁) (m₀ V₂ hV₂)
    (hm₀ V₂ hV₂) (g₁ ≫ c₁) (g₂ ≫ c₂) ?_
  rw [yoneda.map_comp, yoneda.map_comp, Category.assoc, Category.assoc, hc₁, hc₂,
    ← Category.assoc, ← Category.assoc, ← yoneda.map_comp, ← yoneda.map_comp, hcomm]

/-! ### The morphism over `X` -/

/-- The local points of `Z` glue to a morphism from `Y` to `Z`. -/
private theorem exists_hom_of_chartHom (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    (m₀ : ∀ V : SmallEtale B S hS X.1,
      IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V) →
        (hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom))
    (hm₀ : ∀ (V : SmallEtale B S hS X.1)
      (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V)),
      IsChartHom B S hS φ (m₀ V hV)) :
    ∃ d : Y.left.1 ⟶ Z.obj.left.1,
      ∀ (T T' : BigFppfOver B S hS) (y : Y.left.1.obj (op T)) (h : T' ⟶ T)
        (V : SmallEtale B S hS X.1),
        IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V) →
        ∀ m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom, IsChartHom B S hS φ m →
        ∀ c : T' ⟶ hY.pullback V.1.hom,
          yoneda.map c ≫ hY.fst V.1.hom = yoneda.map h ≫ yonedaEquiv.symm y →
          Z.obj.left.1.map h.op (d.app (op T) y) =
            yonedaEquiv (yoneda.map c ≫ yoneda.map m ≫ hZ.fst V.1.hom) := by
  have hZt : Presieve.IsSheaf (BigFppfOver.topology B S hS) Z.obj.left.1 :=
    (isSheaf_iff_isSheaf_of_type _ _).mp Z.obj.left.property.isSheaf
  let pt (T : BigFppfOver B S hS) (y : Y.left.1.obj (op T)) : Z.obj.left.1.obj (op T) :=
    (hZt _ (affineChartLiftSieve_mem B S hS hY y)).amalgamate
      (affineChartLocalFamily B S hS Z hY hZ m₀ y)
      (affineChartLocalFamily_compatible B S hS Z hY hZ φ m₀ hm₀ y)
  have hpt {T T' : BigFppfOver B S hS} (y : Y.left.1.obj (op T)) (h : T' ⟶ T)
      {V : SmallEtale B S hS X.1}
      (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V))
      (m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom) (hm : IsChartHom B S hS φ m)
      (c : T' ⟶ hY.pullback V.1.hom)
      (hc : yoneda.map c ≫ hY.fst V.1.hom = yoneda.map h ≫ yonedaEquiv.symm y) :
      Z.obj.left.1.map h.op (pt T y) =
        yonedaEquiv (yoneda.map c ≫ yoneda.map m ≫ hZ.fst V.1.hom) :=
    ((hZt _ (affineChartLiftSieve_mem B S hS hY y)).valid_glue _ h ⟨⟨V, c⟩, hV, hc⟩).trans
      (affineChartLocalFamily_eq B S hS Z hY hZ φ m₀ hm₀ y h _ hV m hm c hc)
  refine ⟨{ app T := TypeCat.ofHom (pt T.unop), naturality T T' h := ?_ },
    fun T T' y h V hV m hm c hc ↦ hpt y h hV m hm c hc⟩
  refine ConcreteCategory.hom_ext _ _ fun y ↦
    (hZt _ (affineChartLiftSieve_mem B S hS hY (Y.left.1.map h y))).isSeparatedFor.ext ?_
  rintro T'' h' ⟨⟨V, c⟩, hV, hc⟩
  have hc' : yoneda.map c ≫ hY.fst V.1.hom = yoneda.map (h' ≫ h.unop) ≫ yonedaEquiv.symm y := by
    rw [yoneda.map_comp, Category.assoc]
    exact hc.trans (congrArg _ (yonedaEquiv_symm_naturality_left h.unop Y.left.1 y).symm)
  exact (hpt _ h' hV _ (hm₀ V hV) c hc).trans
    ((hpt y (h' ≫ h.unop) hV _ (hm₀ V hV) c hc').symm.trans
      (Functor.map_comp_apply Z.obj.left.1 h h'.op _))

/-- Let `Y` be representable over `X`, let `Z` be affine over `X`, and let `φ` be a morphism from
the direct image algebra of `Z` to that of `Y`.  There is a morphism `d` from `Y` to `Z` over `X`
that is, on the base change along every affine étale chart `V` of `X`, each morphism $Y \times_X V
\to Z \times_X V$ whose pullback of regular functions is the value of `φ` at `V`. -/
theorem exists_overHom_of_algebraHom (Z : AffineOver B S hS X)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y) :
    ∃ d : Y.left.1 ⟶ Z.obj.left.1, d ≫ Z.obj.hom.hom = Y.hom.hom ∧
      ∀ (V : SmallEtale B S hS X.1),
        IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V) →
        ∀ m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom,
          ((BigFppfOver.toScheme B S hS).map m).appTop =
              (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V).inv ≫
                φ.right.hom.app (op V) ≫
                (pushforwardAlgebraSectionsIso B S hS Y hY V).hom →
            hY.fst V.1.hom ≫ d = yoneda.map m ≫ hZ.fst V.1.hom := by
  choose m₀ hm₀ hm₀snd using fun (V : SmallEtale B S hS X.1)
    (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V)) ↦
      exists_chartHom_of_algebraHom B S hS Z hY hZ φ V hV
  obtain ⟨d, hd⟩ := exists_hom_of_chartHom B S hS Z hY hZ φ m₀ hm₀
  have hchart (V : SmallEtale B S hS X.1)
      (hV : IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V))
      (m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom) (hm : IsChartHom B S hS φ m) :
      hY.fst V.1.hom ≫ d = yoneda.map m ≫ hZ.fst V.1.hom := by
    refine yonedaEquiv.injective ?_
    have h := hd _ _ (yonedaEquiv (hY.fst V.1.hom)) (𝟙 _) V hV m hm (𝟙 _)
      (by rw [Equiv.symm_apply_apply])
    rw [op_id, Functor.map_id_apply, yoneda.map_id, Category.id_comp] at h
    rw [yonedaEquiv_comp, h]
  refine ⟨d, hom_ext_of_affineChartBaseChange B S hS Y hY X.property.isSheaf fun V hV ↦ ?_, hchart⟩
  rw [← Category.assoc, hchart V hV (m₀ V hV) (hm₀ V hV), Category.assoc, hZ.w V.1.hom,
    ← Category.assoc, ← yoneda.map_comp, hm₀snd V hV]
  exact (hY.w V.1.hom).symm

/-- Let `f` be a morphism over `X` from `Y` to a space `Z` affine over `X`, and let `φ` be a
morphism from the direct image algebra of `Z` to that of `Y`. If `f` is, on the base change along
every affine étale chart, each chart morphism of `φ`, then `φ` is the map of direct image algebras
of `f`. -/
theorem pushforwardAlgebraMap_eq_of_affineChartHom (Z : AffineOver B S hS X) (f : Y ⟶ Z.obj)
    (hY : yoneda.relativelyRepresentable Y.hom.hom)
    (hZ : yoneda.relativelyRepresentable Z.obj.hom.hom)
    (φ : pushforwardAlgebra B S hS Z.obj ⟶ pushforwardAlgebra B S hS Y)
    (hchart : ∀ (V : SmallEtale B S hS X.1),
      IsAffineOver B S hS ((SmallEtale.toOver B S hS X.1).obj V) →
      ∀ m : hY.pullback V.1.hom ⟶ hZ.pullback V.1.hom,
        ((BigFppfOver.toScheme B S hS).map m).appTop =
            (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V).inv ≫
              φ.right.hom.app (op V) ≫
              (pushforwardAlgebraSectionsIso B S hS Y hY V).hom →
          hY.fst V.1.hom ≫ f.left.hom = yoneda.map m ≫ hZ.fst V.1.hom) :
    pushforwardAlgebraMap B S hS f = φ := by
  refine AlgebraSheaf.Hom.ext (sheafHom_eq_of_affineChart B S hS fun V hV ↦ ?_)
  obtain ⟨m, hm, hmsnd⟩ := exists_chartHom_of_algebraHom B S hS Z hY hZ φ V hV
  have hmeq : m = smallBaseChangeOverMap B S hS f hY hZ V :=
    eq_smallBaseChangeOverMap B S hS f hY hZ V m (hchart V hV m hm).symm hmsnd
  refine (Iso.cancel_iso_hom_right _ _ (pushforwardAlgebraSectionsIso B S hS Y hY V)).mp
    ((Iso.cancel_iso_inv_left (pushforwardAlgebraSectionsIso B S hS Z.obj hZ V) _ _).mp
      ((pushforwardRingMap_app_eq B S hS f hY hZ V).trans ?_))
  rw [← hmeq]
  exact hm

end AlgebraicGeometry.Space

end
