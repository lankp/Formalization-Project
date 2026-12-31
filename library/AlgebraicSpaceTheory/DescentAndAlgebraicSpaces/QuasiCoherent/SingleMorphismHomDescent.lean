/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/SingleMorphismHomDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.EtaleCanonicalDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.HomDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.PairChartNaturality
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.SingleMemberFullness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback

/-!
# Descent of morphisms of modules along a surjective étale morphism

Let `g : Y ⟶ X` be an étale morphism of algebraic spaces. A morphism between the charts of `X`
given by two étale charts `V` and `V'` of `Y` gives two morphisms to `Y` from the algebraic space
of `V`.

## Main definitions

* `AlgebraicGeometry.Space.QuasiCoherentDescent.chartLegFst`: the structure morphism of the chart
  `V`.
* `AlgebraicGeometry.Space.QuasiCoherentDescent.chartLegSnd`: the composition of the given morphism
  with the structure morphism of `V'`.

## Main results

* `AlgebraicGeometry.Space.QuasiCoherentDescent.exists_modulePullback_map_eq_of_dominated`: if `g`
  is surjective, then a morphism `g^*M ⟶ g^*N` which commutes with the canonical comparisons is the
  pullback of a morphism `M ⟶ N`.

## References

* [Stacks, Tag 04W6]
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.QuasiCoherentDescent

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X Y : AlgebraicSpaces B S hS}

/-- The algebraic space represented by the source of an étale chart of `Y`. -/
abbrev chartTestSpace (V : SmallEtale B S hS Y.1) : AlgebraicSpaces B S hS :=
  ⟨yoneda.obj V.1.left, isAlgebraicSpace_yoneda B S hS V.1.left⟩

/-- The first leg: the structure morphism of the chart, as a morphism of algebraic spaces. -/
def chartLegFst (V : SmallEtale B S hS Y.1) : chartTestSpace B S hS V ⟶ Y :=
  ObjectProperty.homMk V.1.hom

/-- The first leg is étale. -/
theorem isEtale_chartLegFst (V : SmallEtale B S hS Y.1) :
    IsEtale B S hS (chartLegFst B S hS V).hom :=
  (isEtale_iff_presheaf_of_yoneda B S hS V.1.hom).2 V.2

variable (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)

/-- The second leg: the morphism of the two chart sources underlying a morphism of the induced
charts of `X`, followed by the structure morphism of the second chart. -/
def chartLegSnd {V V' : SmallEtale B S hS Y.1}
    (k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj V') :
    chartTestSpace B S hS V ⟶ Y :=
  ObjectProperty.homMk (yoneda.map k.hom.left ≫ V'.1.hom)

/-- The two legs have equal composites to `X`. -/
theorem chartLeg_condition {V V' : SmallEtale B S hS Y.1}
    (k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj V') :
    chartLegFst B S hS V ≫ g = chartLegSnd B S hS g hg k ≫ g := by
  apply ObjectProperty.hom_ext
  exact (CostructuredArrow.w k.hom).symm.trans (Category.assoc _ _ _).symm

/-- The second leg is étale. -/
theorem isEtale_chartLegSnd {V V' : SmallEtale B S hS Y.1}
    (k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj V') :
    IsEtale B S hS (chartLegSnd B S hS g hg k).hom := by
  refine isEtale_of_isEtale_over B S hS (isAlgebraicSpace_yoneda B S hS V.1.left) Y.2 X.2
    (chartLegSnd B S hS g hg k).hom ((chartLegSnd B S hS g hg k).hom ≫ g.hom) g.hom ?_ hg rfl
  exact congrArg (fun m : chartTestSpace B S hS V ⟶ X ↦ IsEtale B S hS m.hom)
      (chartLeg_condition B S hS g hg k) ▸
    isEtale_comp B S hS (isEtale_chartLegFst B S hS V) hg

/-- The identity chart of the test space. -/
abbrev chartTestUnit (V : SmallEtale B S hS Y.1) :
    SmallEtale B S hS (chartTestSpace B S hS V).1 :=
  selfChart B S hS V.1.left

/-- The chart of `Y` that the identity chart of the test space induces along the first leg maps to
the chart `V` it was built from, by the identity on underlying objects. -/
def chartUnitFst (V : SmallEtale B S hS Y.1) :
    (smallEtalePostcomp B S hS (chartLegFst B S hS V)
        (isEtale_chartLegFst B S hS V)).obj (chartTestUnit B S hS V) ⟶ V :=
  ObjectProperty.homMk (CostructuredArrow.homMk (𝟙 V.1.left)
    (congrArg (fun t ↦ t ≫ V.1.hom) (yoneda.map_id V.1.left)))

/-- The morphism `chartUnitFst` is an isomorphism. -/
instance isIso_chartUnitFst (V : SmallEtale B S hS Y.1) :
    IsIso (chartUnitFst B S hS V) := by
  refine ⟨ObjectProperty.homMk (CostructuredArrow.homMk (𝟙 V.1.left)
    (((congrArg (fun t ↦ t ≫ 𝟙 (yoneda.obj V.1.left) ≫ V.1.hom)
          (yoneda.map_id V.1.left)).trans (Category.id_comp _)).trans
      (Category.id_comp V.1.hom))), ?_, ?_⟩ <;>
    apply ObjectProperty.hom_ext <;> apply CostructuredArrow.hom_ext <;>
    exact Category.id_comp _

/-- The chart of `Y` that the identity chart of the test space induces along the second leg maps to
the chart `V'`, by the morphism of chart sources underlying `k`. -/
def chartUnitSnd {V V' : SmallEtale B S hS Y.1}
    (k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj V') :
    (smallEtalePostcomp B S hS (chartLegSnd B S hS g hg k)
        (isEtale_chartLegSnd B S hS g hg k)).obj (chartTestUnit B S hS V) ⟶ V' :=
  ObjectProperty.homMk (CostructuredArrow.homMk k.hom.left
    (Category.id_comp (yoneda.map k.hom.left ≫ V'.1.hom)).symm)

/-- The two comparisons factor the given morphism `k` of charts of `X` through the identification
of the two induced charts. -/
theorem map_chartUnitFst_comp {V V' : SmallEtale B S hS Y.1}
    (k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj V') :
    (smallEtalePostcomp B S hS g hg).map (chartUnitFst B S hS V) ≫ k =
      eqToHom (smallEtalePostcomp_obj_congr B S hS
          (isEtale_comp B S hS (isEtale_chartLegFst B S hS V) hg)
          (isEtale_comp B S hS (isEtale_chartLegSnd B S hS g hg k) hg)
          (chartLeg_condition B S hS g hg k)
          (chartTestUnit B S hS V)) ≫
        (smallEtalePostcomp B S hS g hg).map (chartUnitSnd B S hS g hg k) := by
  apply ObjectProperty.hom_ext
  apply CostructuredArrow.hom_ext
  refine Eq.trans ?_ (eqToHom_comp_hom_left B S hS _ _).symm
  rfl

variable {M N : Modules.{u, u} B S hS X.1 X.2}

/-- The restriction of a section along the two sides of a commutative square of charts. -/
private theorem val_map_map_of_comp_eq (F : Modules.{u, u} B S hS X.1 X.2)
    {U₁ U₂ U₃ U₄ : SmallEtale B S hS X.1} {p : U₁ ⟶ U₂} {k : U₂ ⟶ U₄} {e : U₁ ⟶ U₃} {q : U₃ ⟶ U₄}
    (h : p ≫ k = e ≫ q) (t : F.val.obj (.op U₄)) :
    F.val.map p.op (F.val.map k.op t) = F.val.map e.op (F.val.map q.op t) := by
  rw [val_map_comp, val_map_comp, h]

/-- Let `p : U₁ ⟶ V` and `q : U₂ ⟶ V'` be morphisms of charts of `X`, `p` an isomorphism, and let
`p ≫ k = e ≫ q`. Maps of sections that commute with the restrictions along `p`, `q` and `e` commute
with the restriction along `k`. -/
private theorem val_map_comm_of_comp_eq {U₁ U₂ V V' : SmallEtale B S hS X.1} {p : U₁ ⟶ V} [IsIso p]
    {q : U₂ ⟶ V'} {k : V ⟶ V'} {e : U₁ ⟶ U₂} (h : p ≫ k = e ≫ q)
    (φ₁ : M.val.obj (.op U₁) → N.val.obj (.op U₁)) (φ₂ : M.val.obj (.op U₂) → N.val.obj (.op U₂))
    (φ : M.val.obj (.op V) → N.val.obj (.op V)) (φ' : M.val.obj (.op V') → N.val.obj (.op V'))
    (hp : ∀ t, φ₁ (M.val.map p.op t) = N.val.map p.op (φ t))
    (hq : ∀ t, φ₂ (M.val.map q.op t) = N.val.map q.op (φ' t))
    (he : ∀ t, φ₁ (M.val.map e.op t) = N.val.map e.op (φ₂ t)) (s : M.val.obj (.op V')) :
    φ (M.val.map k.op s) = N.val.map k.op (φ' s) :=
  val_map_injective_of_isIso B S hS X N p <| (hp _).symm.trans <|
    (congrArg φ₁ (val_map_map_of_comp_eq B S hS M h s)).trans <| (he _).trans <|
      (congrArg (N.val.map e.op) (hq s)).trans (val_map_map_of_comp_eq B S hS N h _).symm

/-- Let `p : U₁ ⟶ V` and `q : U₂ ⟶ V'` be morphisms of charts of `Y`, `p` an isomorphism, such
that `U₁` and `U₂` induce the same chart of `X`, and let `k` be a morphism of the charts of `X`
induced by `V` and `V'` that is compatible with `p` and `q`. If the étale form of `ψ` commutes with
the identification of the two charts, then it does so with the restriction along `k`. -/
private theorem etaleForm_naturality_of_comp_eq {U₁ U₂ V V' : SmallEtale B S hS Y.1}
    (ψ : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    (p : U₁ ⟶ V) [IsIso p] (q : U₂ ⟶ V')
    {k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj V'}
    {e : (smallEtalePostcomp B S hS g hg).obj U₁ = (smallEtalePostcomp B S hS g hg).obj U₂}
    (h : (smallEtalePostcomp B S hS g hg).map p ≫ k =
      eqToHom e ≫ (smallEtalePostcomp B S hS g hg).map q)
    (he : ∀ t, (etaleForm B S hS g hg ψ).val.app (.op U₁) (M.val.map (eqToHom e).op t) =
      N.val.map (eqToHom e).op ((etaleForm B S hS g hg ψ).val.app (.op U₂) t))
    (s : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj V'))) :
    (etaleForm B S hS g hg ψ).val.app (.op V) (M.val.map k.op s) =
      N.val.map k.op ((etaleForm B S hS g hg ψ).val.app (.op V') s) := by
  obtain ⟨φ, hφ, hr⟩ : ∃ φ : ∀ U : SmallEtale B S hS Y.1,
      M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj U)) →
        N.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj U)),
      (∀ U t, φ U t = (etaleForm B S hS g hg ψ).val.app (.op U) t) ∧
        ∀ {U U' : SmallEtale B S hS Y.1} (c : U' ⟶ U) (t),
          φ U' (M.val.map ((smallEtalePostcomp B S hS g hg).map c).op t) =
            N.val.map ((smallEtalePostcomp B S hS g hg).map c).op (φ U t) :=
    ⟨fun U t ↦ (etaleForm B S hS g hg ψ).val.app (.op U) t, fun _ _ ↦ rfl,
      fun c t ↦ etaleForm_val_app_restrict B S hS g hg ψ c t⟩
  have he' (t) : φ U₁ (M.val.map (eqToHom e).op t) = N.val.map (eqToHom e).op (φ U₂ t) :=
    (hφ _ _).trans ((he t).trans (congrArg (N.val.map (eqToHom e).op) (hφ U₂ t).symm))
  exact (hφ _ _).symm.trans
    ((val_map_comm_of_comp_eq B S hS h (φ U₁) (φ U₂) (φ V) (φ V') (hr p) (hr q) he' s).trans
      (congrArg (N.val.map k.op) (hφ V' s)))

/-- Let `a`, `b : P ⟶ Y` be étale with `a ≫ g = b ≫ g`, and let `U₁` and `U₂` be the charts of `Y`
that a chart of `P` gives along `a` and `b`. If `ψ` commutes with the canonical comparisons for `a`
and `b`, then its étale form commutes with the identification of the induced charts of `X`. -/
private theorem etaleForm_naturality_of_leg_eq {P : AlgebraicSpaces B S hS} {a b : P ⟶ Y}
    (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom) (hab : a ≫ g = b ≫ g)
    {ψ : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N}
    (hψ : (modulePullback B S hS a).map ψ ≫ (canonicalComparison a b g g hab N).hom =
      (canonicalComparison a b g g hab M).hom ≫ (modulePullback B S hS b).map ψ)
    (Z : SmallEtale B S hS P.1) {U₁ U₂ : SmallEtale B S hS Y.1}
    (h₁ : (smallEtalePostcomp B S hS a ha).obj Z = U₁)
    (h₂ : (smallEtalePostcomp B S hS b hb).obj Z = U₂)
    (e : (smallEtalePostcomp B S hS g hg).obj U₁ = (smallEtalePostcomp B S hS g hg).obj U₂)
    (t : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj U₂))) :
    (etaleForm B S hS g hg ψ).val.app (.op U₁) (M.val.map (eqToHom e).op t) =
      N.val.map (eqToHom e).op ((etaleForm B S hS g hg ψ).val.app (.op U₂) t) := by
  subst h₁ h₂
  have h := etaleForm_compat_of_comparison B S hS a b g g hab ha hb hg hg
    (isEtale_comp B S hS ha hg) (isEtale_comp B S hS hb hg) ψ ψ Z _
    (comparison_val_app_of_naturality B S hS a b g g hab ψ ψ hψ Z
      (etaleSect₂Inv B S hS a ha g hg M Z (M.val.map (eqToHom e).op t)))
  rw [etaleSect₂_etaleSect₂Inv B S hS a ha g hg M Z (M.val.map (eqToHom e).op t)] at h
  exact ((eqToHom_val_map_eqToHom B S hS e N _).symm.trans
    (congrArg (N.val.map (eqToHom e).op) h)).trans (congrArg (fun z ↦ N.val.map (eqToHom e).op
      ((etaleForm B S hS g hg ψ).val.app (.op ((smallEtalePostcomp B S hS b hb).obj Z)) z))
      (val_map_eqToHom_eqToHom B S hS e M t))

/-- Let `a`, `b : P ⟶ Y` be étale with `a ≫ g = b ≫ g`, let `U₁` and `U₂` be the charts of `Y` that
a chart of `P` gives along `a` and `b`, and let `k` be a morphism between the charts of `X` given by
charts `V` and `V'` of `Y`. If there are an isomorphism `U₁ ⟶ V` and a morphism `U₂ ⟶ V'` that are
compatible with `k`, and `ψ` commutes with the canonical comparisons for `a` and `b`, then the étale
form of `ψ` commutes with the restriction along `k`. -/
private theorem etaleForm_naturality_of_legs {P : AlgebraicSpaces B S hS} {a b : P ⟶ Y}
    (ha : IsEtale B S hS a.hom) (hb : IsEtale B S hS b.hom) (hab : a ≫ g = b ≫ g)
    {ψ : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N}
    (hψ : (modulePullback B S hS a).map ψ ≫ (canonicalComparison a b g g hab N).hom =
      (canonicalComparison a b g g hab M).hom ≫ (modulePullback B S hS b).map ψ)
    (Z : SmallEtale B S hS P.1) {U₁ U₂ V V' : SmallEtale B S hS Y.1}
    (h₁ : (smallEtalePostcomp B S hS a ha).obj Z = U₁)
    (h₂ : (smallEtalePostcomp B S hS b hb).obj Z = U₂)
    {k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj V'}
    (p : U₁ ⟶ V) [IsIso p] (q : U₂ ⟶ V')
    (e : (smallEtalePostcomp B S hS g hg).obj U₁ = (smallEtalePostcomp B S hS g hg).obj U₂)
    (hpq : (smallEtalePostcomp B S hS g hg).map p ≫ k =
      eqToHom e ≫ (smallEtalePostcomp B S hS g hg).map q)
    (s : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj V'))) :
    (etaleForm B S hS g hg ψ).val.app (.op V) (M.val.map k.op s) =
      N.val.map k.op ((etaleForm B S hS g hg ψ).val.app (.op V') s) :=
  etaleForm_naturality_of_comp_eq B S hS g hg ψ p q hpq
    (etaleForm_naturality_of_leg_eq B S hS g hg ha hb hab hψ Z h₁ h₂ e) s

/-- If `ψ : g^*M ⟶ g^*N` commutes with the canonical comparisons for all `a`, `b : P ⟶ Y` with
`a ≫ g = b ≫ g`, then its étale form commutes with the restriction along each morphism `k` between
the charts of `X` given by charts of `Y`. -/
theorem etaleForm_naturality_of_dominated
    (ψ : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    (hcompat : ∀ (P : AlgebraicSpaces B S hS) (a b : P ⟶ Y) (hab : a ≫ g = b ≫ g),
      (modulePullback B S hS a).map ψ ≫ (canonicalComparison a b g g hab N).hom =
        (canonicalComparison a b g g hab M).hom ≫ (modulePullback B S hS b).map ψ)
    {V V' : SmallEtale B S hS Y.1}
    (k : (smallEtalePostcomp B S hS g hg).obj V ⟶ (smallEtalePostcomp B S hS g hg).obj V')
    (s : M.val.obj (.op ((smallEtalePostcomp B S hS g hg).obj V'))) :
    (etaleForm B S hS g hg ψ).val.app (.op V) (M.val.map k.op s) =
      N.val.map k.op ((etaleForm B S hS g hg ψ).val.app (.op V') s) :=
  etaleForm_naturality_of_legs B S hS g hg (isEtale_chartLegFst B S hS V)
    (isEtale_chartLegSnd B S hS g hg k) (chartLeg_condition B S hS g hg k)
    (hcompat _ _ _ (chartLeg_condition B S hS g hg k)) (chartTestUnit B S hS V) rfl rfl
    (chartUnitFst B S hS V) (chartUnitSnd B S hS g hg k) _
    (map_chartUnitFst_comp B S hS g hg k) s

include hg in
/-- Let `g : Y ⟶ X` be a surjective étale morphism. A morphism `g^*M ⟶ g^*N` that commutes with the
canonical comparisons for all `a`, `b : P ⟶ Y` with `a ≫ g = b ≫ g` is the inverse image of a
morphism `M ⟶ N`. -/
theorem exists_modulePullback_map_eq_of_dominated
    (hcov : IsEtaleCovering B S hS (fun _ : Unit ↦ Y.1) (fun _ ↦ g.hom))
    (ψ : (modulePullback B S hS g).obj M ⟶ (modulePullback B S hS g).obj N)
    (hcompat : ∀ (P : AlgebraicSpaces B S hS) (a b : P ⟶ Y) (hab : a ≫ g = b ≫ g),
      (modulePullback B S hS a).map ψ ≫ (canonicalComparison a b g g hab N).hom =
        (canonicalComparison a b g g hab M).hom ≫ (modulePullback B S hS b).map ψ) :
    ∃ χ : M ⟶ N, (modulePullback B S hS g).map χ = ψ :=
  exists_modulePullback_map_eq_single B S hS g hg hcov ψ
    fun _ _ k t ↦ etaleForm_naturality_of_dominated B S hS g hg ψ hcompat k t

end AlgebraicGeometry.Space.QuasiCoherentDescent

end
