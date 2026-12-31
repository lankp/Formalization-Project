/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoincidenceLocusAlongPairs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupFlatBaseChange
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IdealSupAffineSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedSubspaceCoincidenceLocus

/-!
# Coincidence of closed subspaces along pairs of morphisms

Let `C` and `L` be closed subspaces of an algebraic space `X` whose intersection `E` is an effective
Cartier divisor, and `c₁, c₂ : W ⟶ X` morphisms from a Noetherian algebraic space such that `c₁⁻¹ C
∩ c₂⁻¹ C ⊆ cᵢ⁻¹ L` for `i = 1, 2`.

## Main results

* `exists_mem_specializes_of_mem_closure_of_isOpen`: in a Noetherian quasi-sober space a point of
  the closure of an open set is a specialization of one of its points
* `AlgebraicGeometry.Scheme.exists_valuationRing_of_specializes`: a specialization of points of a
  scheme is dominated by a valuation ring
* `AlgebraicGeometry.Space.mem_coincidenceLocus_or_of_mem_closure`: if `O ⊆ |W|` is open and `c₁(O)`
  and `c₂(O)` do not meet `E`, then every point of the closure of `O` has its image under `c₁` or
  `c₂` in the coincidence locus of `C` and `E`

## References

* [Stacks Project, Tag 0F4B](https://stacks.math.columbia.edu/tag/0F4B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

/-- In a Noetherian quasi-sober space a point of the closure of an open set is a specialization of
one of its points. -/
theorem exists_mem_specializes_of_mem_closure_of_isOpen {X : Type*} [TopologicalSpace X]
    [NoetherianSpace X] [QuasiSober X] {O : Set X} (hO : IsOpen O) {x : X}
    (hx : x ∈ closure O) : ∃ y ∈ O, y ⤳ x := by
  obtain ⟨T, hTfin, hTcl, hTirr, hT⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible (isClosed_closure (s := O))
  set T' := {t ∈ T | (t ∩ O).Nonempty}
  have hsub : O ⊆ ⋃₀ T' := by
    intro y hy
    obtain ⟨t, ht, hyt⟩ : y ∈ ⋃₀ T := hT ▸ subset_closure hy
    exact ⟨t, ⟨ht, y, hyt, hy⟩, hyt⟩
  have hcl : IsClosed (⋃₀ T') :=
    (hTfin.subset fun _ h ↦ h.1).isClosed_sUnion fun t ht ↦ hTcl t ht.1
  obtain ⟨t, ⟨htT, hne⟩, hxt⟩ := closure_minimal hsub hcl hx
  obtain ⟨y, hy⟩ := QuasiSober.sober (hTirr t htT) (hTcl t htT)
  exact ⟨y, (hy.mem_open_set_iff hO).2 hne, hy.specializes hxt⟩

namespace AlgebraicGeometry

/-- For a specialization `x ⤳ y` in a scheme `G` there are a valuation ring `A` and a ring
homomorphism `φ : Γ(G) ⟶ A` such that `φ r ≠ 0` if `x ∈ D(r)`, and `y ∈ D(r)` if `φ r` is a unit. -/
theorem Scheme.exists_valuationRing_of_specializes (G : Scheme.{u}) {x y : G} (h : x ⤳ y) :
    ∃ (A : Type u) (_ : CommRing A) (_ : IsDomain A) (_ : ValuationRing A)
      (φ : Γ(G, ⊤) →+* A),
      (∀ r, x ∈ G.basicOpen r → φ r ≠ 0) ∧ (∀ r, IsUnit (φ r) → y ∈ G.basicOpen r) := by
  have hx : x ∈ (⊤ : G.Opens) := Set.mem_univ x
  have hy : y ∈ (⊤ : G.Opens) := Set.mem_univ y
  let f : G.presheaf.stalk y →+* G.residueField x :=
    (G.presheaf.stalkSpecializes h ≫ G.residue x).hom
  obtain ⟨V, hV, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  let g : G.presheaf.stalk y →+* V := f.codRestrict V.toSubring hV
  refine ⟨V, inferInstance, inferInstance, inferInstance,
    g.comp (G.presheaf.germ ⊤ y hy).hom, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · intro h0
    have h1 : f (G.presheaf.germ ⊤ y hy r) = 0 := congrArg Subtype.val h0
    have h2 : f (G.presheaf.germ ⊤ y hy r) = G.residue x (G.presheaf.germ ⊤ x hx r) :=
      congrArg (G.residue x)
        (CategoryTheory.congr_fun (G.presheaf.germ_stalkSpecializes hy h) r)
    rw [h2] at h1
    have hu : IsUnit (G.presheaf.germ ⊤ x hx r) := (G.mem_basicOpen (f := r) x hx).1 hr
    exact (hu.map (G.residue x).hom).ne_zero h1
  · have hu : IsUnit (G.presheaf.germ ⊤ y hy r) := (isUnit_map_iff g _).1 hr
    exact (G.mem_basicOpen (f := r) y hy).2 hu

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- On an affine étale chart, the global sections of the ideal sheaf of a closed subspace are its
defining ideal. -/
theorem chartKer_ideal_top_eq_definingIdealAt (Z : ClosedSubspaces B S hS X.1)
    (V : SmallEtale B S hS X.1) [IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)] :
    (chartKer B S hS X Z V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩ =
      definingIdealAt B S hS X Z (op V) := by
  rw [chartKer_eq, ker_rep_snd_eq_ofIdealTop_definingIdealAt]
  exact DCAG.Divisors.ideal_ofIdealTop_top _ _

/-- On an affine étale chart, the ideal of an intersection of two closed subspaces is the sum of
their ideals. -/
theorem chartKer_ideal_top_schemeTheoreticIntersection (C L : ClosedSubspaces B S hS X.1)
    (V : SmallEtale B S hS X.1) [IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)] :
    (chartKer B S hS X (schemeTheoreticIntersection B S hS X.1 X.2 C L) V.1.hom).ideal
        ⟨⊤, isAffineOpen_top _⟩ =
      (chartKer B S hS X C V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩ ⊔
        (chartKer B S hS X L V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩ := by
  rw [chartKer_ideal_top_eq_definingIdealAt, chartKer_ideal_top_eq_definingIdealAt,
    chartKer_ideal_top_eq_definingIdealAt]
  exact definingIdealAt_inf_of_isAffine B S hS X C L (A := V)
    (show IsAffine (chartScheme V) from ‹IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)›)

/-- Let `V` be an affine étale chart of `X` on which the ideal of `C ∩ L` is generated by `t`, and
`m : G ⟶ V` and `φ : Γ(G) ⟶ A` a morphism of schemes and a ring homomorphism to a valuation ring,
with `φ r ≠ 0` for `x ∈ D(r)` and `y ∈ D(r)` for `φ r` a unit.  If `m x ∈ D(t)` and the ideal of `L`
in `A` is contained in that of `C`, then the image of `m y` in `X` lies in the coincidence locus of
`C` and `C ∩ L`. -/
private theorem mem_coincidenceLocus_of_sup_map_eq (C L : ClosedSubspaces B S hS X.1)
    {G : Scheme.{u}}
    {A : Type u} [CommRing A] [IsDomain A] [ValuationRing A] {φ : Γ(G, ⊤) →+* A} {x y : G}
    (hφ0 : ∀ r, x ∈ G.basicOpen r → φ r ≠ 0) (hφu : ∀ r, IsUnit (φ r) → y ∈ G.basicOpen r)
    (V : SmallEtale B S hS X.1) [IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)]
    (t : Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤))
    (ht : (chartKer B S hS X (schemeTheoreticIntersection B S hS X.1 X.2 C L) V.1.hom).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {t})
    (m : G ⟶ (BigFppfOver.toScheme B S hS).obj V.1.left)
    (hm : m x ∈ ((BigFppfOver.toScheme B S hS).obj V.1.left).basicOpen t)
    (w : points B S hS (yoneda.obj V.1.left)) (hw : pointsToScheme B S hS _ w = m y)
    (hsup : (((chartKer B S hS X C V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map m.appTop.hom).map φ ⊔
        (((chartKer B S hS X L V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map m.appTop.hom).map φ =
      (((chartKer B S hS X C V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map m.appTop.hom).map φ) :
    pointsMap B S hS _ V.1.hom w ∈
      coincidenceLocus B S hS X C (schemeTheoreticIntersection B S hS X.1 X.2 C L) := by
  refine mem_coincidenceLocus_of_mem_map B S hS X C _ V.1.hom V.2 ht ?_
    (φ.comp m.appTop.hom) ?_ ?_ w ?_
  · rw [chartKer_ideal_top_schemeTheoreticIntersection]
    exact le_sup_left
  · refine IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (hφ0 _ ?_)
    change x ∈ G.basicOpen (m.app ⊤ t)
    rw [← Scheme.preimage_basicOpen]
    exact hm
  · have e : Ideal.map (φ.comp m.appTop.hom)
          ((chartKer B S hS X C V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩) =
        Ideal.map (φ.comp m.appTop.hom) ((chartKer B S hS X
          (schemeTheoreticIntersection B S hS X.1 X.2 C L) V.1.hom).ideal
            ⟨⊤, isAffineOpen_top _⟩) := by
      rw [chartKer_ideal_top_schemeTheoreticIntersection, Ideal.map_sup,
        ← Ideal.map_map, ← Ideal.map_map, hsup]
    rw [e, ht]
    exact Ideal.mem_map_of_mem _ (Ideal.mem_span_singleton_self t)
  · intro r hr
    have : y ∈ G.basicOpen (m.app ⊤ r) := hφu _ hr
    rw [← Scheme.preimage_basicOpen] at this
    rwa [hw]

/-- Let `Va` and `Vb` be affine étale charts of `X` on which the ideal of `C ∩ L` is generated by
`ta` and `tb`, and `ma : G ⟶ Va` and `mb : G ⟶ Vb` morphisms such that the ideals of `L` in `Γ(G)`
are contained in the sum of the two ideals of `C`.  Let `x ⤳ y` be a specialization in `G` with `ma
x ∈ D(ta)` and `mb x ∈ D(tb)`.  Then the image of `ma y` or of `mb y` in `X` lies in the coincidence
locus of `C` and `C ∩ L`. -/
theorem mem_coincidenceLocus_or_of_specializes (C L : ClosedSubspaces B S hS X.1)
    (Va Vb : SmallEtale B S hS X.1) [IsAffine ((BigFppfOver.toScheme B S hS).obj Va.1.left)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Vb.1.left)] {ta tb}
    (hta : (chartKer B S hS X (schemeTheoreticIntersection B S hS X.1 X.2 C L) Va.1.hom).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {ta})
    (htb : (chartKer B S hS X (schemeTheoreticIntersection B S hS X.1 X.2 C L) Vb.1.hom).ideal
      ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {tb})
    {G : Scheme.{u}} (ma : G ⟶ (BigFppfOver.toScheme B S hS).obj Va.1.left)
    (mb : G ⟶ (BigFppfOver.toScheme B S hS).obj Vb.1.left)
    (hLa : ((chartKer B S hS X L Va.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map ma.appTop.hom ≤
      ((chartKer B S hS X C Va.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map ma.appTop.hom ⊔
        ((chartKer B S hS X C Vb.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map mb.appTop.hom)
    (hLb : ((chartKer B S hS X L Vb.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map mb.appTop.hom ≤
      ((chartKer B S hS X C Va.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map ma.appTop.hom ⊔
        ((chartKer B S hS X C Vb.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map mb.appTop.hom)
    {x y : G} (hxy : x ⤳ y)
    (hxa : ma x ∈ ((BigFppfOver.toScheme B S hS).obj Va.1.left).basicOpen ta)
    (hxb : mb x ∈ ((BigFppfOver.toScheme B S hS).obj Vb.1.left).basicOpen tb)
    (wa : points B S hS (yoneda.obj Va.1.left)) (hwa : pointsToScheme B S hS _ wa = ma y)
    (wb : points B S hS (yoneda.obj Vb.1.left)) (hwb : pointsToScheme B S hS _ wb = mb y) :
    pointsMap B S hS _ Va.1.hom wa ∈
        coincidenceLocus B S hS X C (schemeTheoreticIntersection B S hS X.1 X.2 C L) ∨
      pointsMap B S hS _ Vb.1.hom wb ∈
        coincidenceLocus B S hS X C (schemeTheoreticIntersection B S hS X.1 X.2 C L) := by
  obtain ⟨A, _, _, _, φ, hφ0, hφu⟩ := G.exists_valuationRing_of_specializes hxy
  have hNa := Ideal.map_mono (f := φ) hLa
  have hNb := Ideal.map_mono (f := φ) hLb
  rw [Ideal.map_sup] at hNa hNb
  rcases ValuationRing.sup_eq_left_or_sup_eq_left_of_le_sup hNa hNb with h | h
  · exact Or.inl
      (mem_coincidenceLocus_of_sup_map_eq B S hS X C L hφ0 hφu Va ta hta ma hxa wa hwa h)
  · exact Or.inr
      (mem_coincidenceLocus_of_sup_map_eq B S hS X C L hφ0 hφu Vb tb htb mb hxb wb hwb h)

section PointTopology

attribute [local instance] pointTopology

/-- A point of an étale chart of an algebraic space lies on an affine open subscheme of the chart.
-/
private theorem exists_isAffine_smallEtale_of_point {W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (G : SmallEtale B S hS W) (q : points B S hS (yoneda.obj G.1.left)) :
    ∃ (G₀ : SmallEtale B S hS W) (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj G₀.1.left))
      (i : G₀.1.left ⟶ G.1.left) (z : points B S hS (yoneda.obj G₀.1.left)),
      yoneda.map i ≫ G.1.hom = G₀.1.hom ∧ pointsMap B S hS _ (yoneda.map i) z = q := by
  obtain ⟨A, hA, hqA, -⟩ := exists_isAffineOpen_mem_and_subset
    (show pointsToScheme B S hS _ q ∈
      (⊤ : ((BigFppfOver.toScheme B S hS).obj G.1.left).Opens) from trivial)
  refine ⟨(chartOpens B S hS G).obj A, hA, chartOpenOverι B S hS G A,
    (schemePointsHomeomorph B S hS _).symm ⟨pointsToScheme B S hS _ q, hqA⟩, rfl, ?_⟩
  refine injective_pointsToScheme B S hS _ ((pointsToScheme_pointsMap_yoneda B S hS _ _).trans ?_)
  rw [← schemePointsHomeomorph_apply]
  exact congrArg ((BigFppfOver.toScheme B S hS).map (chartOpenOverι B S hS G A))
    (Homeomorph.apply_symm_apply _ _)

/-- Let `c₁, c₂ : W ⟶ X` be morphisms, `w` a point of `W`, and `Va`, `Vb` étale charts of `X` at the
images of `w`.  There is an affine étale chart of `W` at `w` which maps to `Va` over `c₁` and to
`Vb` over `c₂`. -/
private theorem exists_isAffine_smallEtale_hom_hom {W : AlgebraicSpaces B S hS} (c₁ c₂ : W ⟶ X)
    (Va Vb : SmallEtale B S hS X.1) (w : points B S hS W.1)
    {va : points B S hS (yoneda.obj Va.1.left)} {vb : points B S hS (yoneda.obj Vb.1.left)}
    (hva : pointsMap B S hS _ Va.1.hom va = pointsMap B S hS _ c₁.hom w)
    (hvb : pointsMap B S hS _ Vb.1.hom vb = pointsMap B S hS _ c₂.hom w) :
    ∃ (G : SmallEtale B S hS W.1) (_ : IsAffine ((BigFppfOver.toScheme B S hS).obj G.1.left))
      (ma : G.1.left ⟶ Va.1.left) (mb : G.1.left ⟶ Vb.1.left)
      (z : points B S hS (yoneda.obj G.1.left)), yoneda.map ma ≫ Va.1.hom = G.1.hom ≫ c₁.hom ∧
        yoneda.map mb ≫ Vb.1.hom = G.1.hom ≫ c₂.hom ∧ pointsMap B S hS _ G.1.hom z = w := by
  obtain ⟨U, σ, hσs, hσe⟩ := W.2.exists_atlas
  obtain ⟨p, hp⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS W.1 W.2 U σ).1 hσs w
  have hVa := Va.2
  have hVb := Vb.2
  set τa : yoneda.obj U ⟶ X.1 := σ ≫ c₁.hom with hτa
  obtain ⟨qa, -, hqa⟩ := exists_points_of_isPullback B S hS
    (hVa.rep.isPullback' τa) va p (by rw [hva, hτa, pointsMap_comp_apply, hp])
  set τb : yoneda.obj (hVa.rep.pullback τa) ⟶ X.1 :=
    yoneda.map (hVa.rep.snd τa) ≫ σ ≫ c₂.hom with hτb
  obtain ⟨qb, -, hqb⟩ := exists_points_of_isPullback B S hS (hVb.rep.isPullback' τb) vb qa
    (by rw [hvb, hτb, pointsMap_comp_apply, pointsMap_comp_apply, hqa, hp])
  have hket : Etale ((BigFppfOver.toScheme B S hS).map (hVb.rep.snd τb ≫ hVa.rep.snd τa)) := by
    have h₁ : Etale ((BigFppfOver.toScheme B S hS).map (hVb.rep.snd τb)) := hVb.property_snd τb
    have h₂ : Etale ((BigFppfOver.toScheme B S hS).map (hVa.rep.snd τa)) := hVa.property_snd τa
    rw [Functor.map_comp]
    infer_instance
  obtain ⟨G, hG, i, z, hi, hz⟩ := exists_isAffine_smallEtale_of_point B S hS
    ⟨CostructuredArrow.mk (yoneda.map (hVb.rep.snd τb ≫ hVa.rep.snd τa) ≫ σ),
      etale_comp_of_scheme B S hS _ σ hket hσe⟩ qb
  dsimp only [CostructuredArrow.mk_hom_eq_self] at hi
  refine ⟨G, hG, i ≫ hVb.rep.snd τb ≫ hVa.rep.fst' τa, i ≫ hVb.rep.fst' τb, z, ?_, ?_, ?_⟩
  · rw [← hi]
    simp only [Functor.map_comp, Category.assoc, (hVa.rep.isPullback' τa).w, hτa]
  · rw [← hi]
    simp only [Functor.map_comp, Category.assoc, (hVb.rep.isPullback' τb).w, hτb]
  · rw [← hi, pointsMap_comp_apply, hz, Functor.map_comp, pointsMap_comp_apply,
      pointsMap_comp_apply]
    refine Eq.trans (congrArg (fun a ↦ pointsMap B S hS _ σ
      (pointsMap B S hS _ (yoneda.map (hVa.rep.snd τa)) a)) hqb) ?_
    rw [hqa, hp]

/-- Let `W` be a Noetherian algebraic space, `O` an open set of points, `G` an affine étale chart
and `z` a point of `G` whose image lies in the closure of `O`.  Then `z` is a specialization of a
point of `G` over `O`. -/
private theorem exists_specializes_of_mem_closure
    {W : AlgebraicSpaces B S hS} (hN : IsNoetherian B S hS W.1) {O : Set (points B S hS W.1)}
    (hO : IsOpen O) (G : SmallEtale B S hS W.1)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj G.1.left)]
    {z : points B S hS (yoneda.obj G.1.left)} (hz : pointsMap B S hS _ G.1.hom z ∈ closure O) :
    ∃ x : points B S hS (yoneda.obj G.1.left), pointsMap B S hS _ G.1.hom x ∈ O ∧
      pointsToScheme B S hS _ x ⤳ pointsToScheme B S hS _ z := by
  let e := schemePointsHomeomorph B S hS G.1.left
  have hcl : z ∈ closure (pointsMap B S hS _ G.1.hom ⁻¹' O) :=
    (isOpenMap_pointsMap_of_presheafEtale B S hS _ G.2).preimage_closure_subset_closure_preimage hz
  have : IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj G.1.left) :=
    (exists_atlas_iff_forall_etale B S hS W.1 (fun T : Scheme.{u} ↦ IsLocallyNoetherian T)
      W.2).mp hN.2.2 G.1.left G.1.hom G.2
  have : AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj G.1.left) := {}
  obtain ⟨x, hxO, hxz⟩ := exists_mem_specializes_of_mem_closure_of_isOpen
    (e.isOpenMap _ (hO.preimage (continuous_pointsMap B S hS G.1.hom)))
    (e.image_closure _ ▸ Set.mem_image_of_mem e hcl)
  obtain ⟨x, hx, rfl⟩ := hxO
  exact ⟨x, hx, hxz⟩

/-- Let `V` be an affine étale chart of `X` on which the ideal of the closed subspace `E` is
generated by `t`.  A point of `V` whose image in `X` does not lie in `E` lies in `D(t)`. -/
private theorem pointsToScheme_mem_basicOpen (E : ClosedSubspaces B S hS X.1)
    (V : SmallEtale B S hS X.1) [IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)]
    {t : Γ((BigFppfOver.toScheme B S hS).obj V.1.left, ⊤)}
    (ht : (chartKer B S hS X E V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩ = Ideal.span {t})
    {z : points B S hS (yoneda.obj V.1.left)}
    (hz : pointsMap B S hS _ V.1.hom z ∉ subspacePointSet B S hS X.1 E.1) :
    pointsToScheme B S hS _ z ∈ ((BigFppfOver.toScheme B S hS).obj V.1.left).basicOpen t := by
  rw [mem_subspacePointSet_iff_mem_support_chartKer,
    Scheme.IdealSheafData.mem_support_iff_of_mem (U := ⟨⊤, isAffineOpen_top _⟩) trivial, ht] at hz
  by_contra hnot
  refine hz ((Scheme.mem_zeroLocus_iff _ _ _).2 fun f hf hfx ↦ hnot ?_)
  obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.1 hf
  rw [Scheme.basicOpen_mul] at hfx
  exact hfx.2

/-- Let `G` be an affine étale chart of `W` with morphisms `ma`, `mb` and `m` to affine étale charts
of `X` over `c₁`, `c₂` and `c`.  If `c₁⁻¹ C ∩ c₂⁻¹ C ⊆ c⁻¹ L`, then the ideal of `L` in `Γ(G)` is
contained in the sum of the two ideals of `C`. -/
private theorem map_ideal_le_sup_of_inf_preimage_le {W : AlgebraicSpaces B S hS} {c₁ c₂ c : W ⟶ X}
    {C L : ClosedSubspaces B S hS X.1} {Va Vb V : SmallEtale B S hS X.1}
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Va.1.left)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj Vb.1.left)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)] (G : SmallEtale B S hS W.1)
    [hG : IsAffine ((BigFppfOver.toScheme B S hS).obj G.1.left)] {ma : G.1.left ⟶ Va.1.left}
    {mb : G.1.left ⟶ Vb.1.left} {m : G.1.left ⟶ V.1.left}
    (hma : yoneda.map ma ≫ Va.1.hom = G.1.hom ≫ c₁.hom)
    (hmb : yoneda.map mb ≫ Vb.1.hom = G.1.hom ≫ c₂.hom)
    (hm : yoneda.map m ≫ V.1.hom = G.1.hom ≫ c.hom)
    (hle : (preimageClosedSubspace c₁ C).1 ⊓ (preimageClosedSubspace c₂ C).1 ≤
      (preimageClosedSubspace c L).1) :
    ((chartKer B S hS X L V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map
        ((BigFppfOver.toScheme B S hS).map m).appTop.hom ≤
      ((chartKer B S hS X C Va.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map
          ((BigFppfOver.toScheme B S hS).map ma).appTop.hom ⊔
        ((chartKer B S hS X C Vb.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map
          ((BigFppfOver.toScheme B S hS).map mb).appTop.hom := by
  have hmap {c : W ⟶ X} (D : ClosedSubspaces B S hS X.1) {V : SmallEtale B S hS X.1}
      [IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)] {m : G.1.left ⟶ V.1.left}
      (hm : yoneda.map m ≫ V.1.hom = G.1.hom ≫ c.hom) :
      ((chartKer B S hS X D V.1.hom).ideal ⟨⊤, isAffineOpen_top _⟩).map
        ((BigFppfOver.toScheme B S hS).map m).appTop.hom =
          definingIdealAt B S hS W (preimageClosedSubspace c D) (op G) :=
    (congrArg _ (chartKer_ideal_top_eq_definingIdealAt B S hS X D V)).trans
      (definingIdealAt_preimage_eq_map B S hS c D V G m hm).symm
  rw [hmap L hm, hmap C hma, hmap C hmb]
  exact (definingIdealAt_antitone B S hS W (schemeTheoreticIntersection B S hS W.1 W.2
    (preimageClosedSubspace c₁ C) (preimageClosedSubspace c₂ C)) (preimageClosedSubspace c L) hle
    G).trans (definingIdealAt_inf_of_isAffine B S hS W (preimageClosedSubspace c₁ C)
      (preimageClosedSubspace c₂ C) (A := G) hG).le

/-- Let `C` and `L` be closed subspaces of `X` whose intersection `E` is an effective Cartier
divisor, and `c₁, c₂ : W ⟶ X` morphisms from a Noetherian algebraic space with `c₁⁻¹ C ∩ c₂⁻¹ C ⊆
cᵢ⁻¹ L` for `i = 1, 2`.  Let `O ⊆ |W|` be open with `c₁(O)` and `c₂(O)` disjoint from `E`.  Then
every point of the closure of `O` has its image under `c₁` or `c₂` in the coincidence locus of `C`
and `E`. -/
theorem mem_coincidenceLocus_or_of_mem_closure
    {W : AlgebraicSpaces B S hS} (hN : IsNoetherian B S hS W.1) (c₁ c₂ : W ⟶ X)
    (C L : ClosedSubspaces B S hS X.1)
    (hE : IsEffectiveCartierDivisor B S hS X (schemeTheoreticIntersection B S hS X.1 X.2 C L))
    (h₁ : (preimageClosedSubspace c₁ C).1 ⊓ (preimageClosedSubspace c₂ C).1 ≤
      (preimageClosedSubspace c₁ L).1)
    (h₂ : (preimageClosedSubspace c₁ C).1 ⊓ (preimageClosedSubspace c₂ C).1 ≤
      (preimageClosedSubspace c₂ L).1)
    {O : Set (points B S hS W.1)} (hO : IsOpen O)
    (hO₁ : ∀ o ∈ O, pointsMap B S hS _ c₁.hom o ∉
      subspacePointSet B S hS X.1 (schemeTheoreticIntersection B S hS X.1 X.2 C L).1)
    (hO₂ : ∀ o ∈ O, pointsMap B S hS _ c₂.hom o ∉
      subspacePointSet B S hS X.1 (schemeTheoreticIntersection B S hS X.1 X.2 C L).1)
    {w : points B S hS W.1} (hw : w ∈ closure O) :
    pointsMap B S hS _ c₁.hom w ∈
        coincidenceLocus B S hS X C (schemeTheoreticIntersection B S hS X.1 X.2 C L) ∨
      pointsMap B S hS _ c₂.hom w ∈
        coincidenceLocus B S hS X C (schemeTheoreticIntersection B S hS X.1 X.2 C L) := by
  have hpr := hasAffinePrincipalEtaleNeighborhoods_of_isEffectiveCartier B S hS X _ hE
  obtain ⟨Va, va, haffa, hva, ta, -, hta⟩ :=
    exists_affine_chart_isRegular_span_of_hasAffinePrincipal B S hS X _ hpr
      (pointsMap B S hS _ c₁.hom w)
  obtain ⟨Vb, vb, haffb, hvb, tb, -, htb⟩ :=
    exists_affine_chart_isRegular_span_of_hasAffinePrincipal B S hS X _ hpr
      (pointsMap B S hS _ c₂.hom w)
  replace hta := (chartKer_ideal_top_eq_definingIdealAt B S hS X _ Va).trans hta
  replace htb := (chartKer_ideal_top_eq_definingIdealAt B S hS X _ Vb).trans htb
  obtain ⟨G, _, ma, mb, z, hma, hmb, rfl⟩ :=
    exists_isAffine_smallEtale_hom_hom B S hS X c₁ c₂ Va Vb w hva hvb
  obtain ⟨x, hxO, hxz⟩ := exists_specializes_of_mem_closure B S hS hN hO G hw
  have hxa := pointsToScheme_mem_basicOpen B S hS X _ Va hta
    (z := pointsMap B S hS _ (yoneda.map ma) x)
    (by rw [← pointsMap_comp_apply, hma, pointsMap_comp_apply]; exact hO₁ _ hxO)
  have hxb := pointsToScheme_mem_basicOpen B S hS X _ Vb htb
    (z := pointsMap B S hS _ (yoneda.map mb) x)
    (by rw [← pointsMap_comp_apply, hmb, pointsMap_comp_apply]; exact hO₂ _ hxO)
  rw [pointsToScheme_pointsMap_yoneda] at hxa hxb
  have hres := mem_coincidenceLocus_or_of_specializes B S hS X C L Va Vb hta htb _ _
    (map_ideal_le_sup_of_inf_preimage_le B S hS X G hma hmb hma h₁)
    (map_ideal_le_sup_of_inf_preimage_le B S hS X G hma hmb hmb h₂) hxz hxa hxb _
    (pointsToScheme_pointsMap_yoneda B S hS _ z) _ (pointsToScheme_pointsMap_yoneda B S hS _ z)
  rwa [← pointsMap_comp_apply, ← pointsMap_comp_apply, hma, hmb, pointsMap_comp_apply,
    pointsMap_comp_apply] at hres

end PointTopology

end Space

end AlgebraicGeometry
