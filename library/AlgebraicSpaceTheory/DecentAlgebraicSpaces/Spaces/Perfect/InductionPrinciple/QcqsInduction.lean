/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/InductionPrinciple/QcqsInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.Strata
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.SchemeCase
import SchemeTheory.MorphismsOfSchemes.FibreDimension.Comparison

/-!
# The induction principle for quasi-compact and quasi-separated algebraic spaces

A property of the algebraic spaces étale over `X` that holds for the affine ones and passes along
elementary distinguished squares with affine étale member holds for all quasi-compact and
quasi-separated ones.  The proof is a descending induction along a finite filtration by open
subspaces (Stacks 07ST), whose steps are elementary distinguished squares.

## Main results

* `AlgebraicGeometry.Space.isElementaryDistinguishedSquare_of_reducedStratum`: the steps of the
  filtration.
* `AlgebraicGeometry.Space.qcqs_induction_on`: the induction principle (Stacks 08GP).
* `AlgebraicGeometry.Space.qcqs_induction_on_self`: the case of the space `X` itself.

## References

* [Stacks Project, Tag 07ST](https://stacks.math.columbia.edu/tag/07ST)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The empty space -/

/-- A sheaf has exactly one section over the empty scheme. -/
private theorem nonempty_unique_obj_initialObj (F : Sheaf (BigFppfOver.topology B S hS) (Type u)) :
    Nonempty (Unique (F.1.obj (op (BigFppfOver.empty B S hS)))) := by
  have hE : B.Contains (∅ : Scheme.{u}) := Scheme.size_empty_le_aleph0.trans_lt B.aleph0_lt_cutoff
  refine ⟨Types.isTerminalEquivUnique _ (Sheaf.isTerminalOfBotCover F _ ?_)⟩
  rw [BigFppfOver.topology, GrothendieckTopology.mem_over_iff, map_bot]
  exact BigFppfSite.bot_mem_topology_obj_contains_empty B hE

/-- The empty scheme represents the empty open subspace of an algebraic space, the last term of the
filtration of `exists_finiteFiltration_of_isQuasiCompactSpace` ([Stacks, Tag 07ST]). -/
theorem nonempty_sheafify_bot_iso_initialObj (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B S hS X) :
    Nonempty (((⊥ : Subfunctor X).sheafify (BigFppfOver.topology B S hS)).toFunctor ≅
      yoneda.obj (BigFppfOver.empty B S hS)) := by
  let J := BigFppfOver.topology B S hS
  let bot : Subfunctor X := ⊥
  have hI : Presieve.IsSheaf J (bot.sheafify J).toFunctor :=
    bot.sheafify_isSheaf ((isSheaf_iff_isSheaf_of_type J X).1 hX.isSheaf)
  have hE := (isAlgebraicSpace_yoneda B S hS (BigFppfOver.empty B S hS)).isSheaf
  obtain ⟨uI⟩ := nonempty_unique_obj_initialObj B S hS ⟨_, (isSheaf_iff_isSheaf_of_type J _).2 hI⟩
  obtain ⟨uE⟩ := nonempty_unique_obj_initialObj B S hS ⟨_, hE⟩
  let f : bot.toFunctor ⟶ yoneda.obj (BigFppfOver.empty B S hS) :=
    { app _ := ↾fun x ↦ (Set.notMem_empty _ x.2).elim
      naturality _ _ _ := by ext x; exact (Set.notMem_empty _ x.2).elim }
  exact ⟨bot.sheafifyLift f ((isSheaf_iff_isSheaf_of_type J _).1 hE), yonedaEquiv.symm uI.default,
    bot.to_sheafify_lift_unique hI _ _ (by ext _ x; exact (Set.notMem_empty _ x.2).elim),
    yonedaEquiv.injective (uE.instSubsingleton.elim _ _)⟩

/-! ### The steps of the filtration -/

/-- Let `I ⊆ J` be open subspaces of an algebraic space `F`, `T` a reduced closed subspace of `J`
with the points of `J` that do not lie in `I`, and `f : V ⟶ J` an étale morphism that is an
isomorphism over `T`.  Then `I ⊆ J` and `f` form an elementary distinguished square. -/
theorem isElementaryDistinguishedSquare_of_reducedStratum
    {F V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hV : IsAlgebraicSpace B S hS V) (I J : Subfunctor F) (hI : IsOpenSubspace B S hS I)
    (hJ : IsOpenSubspace B S hS J) (hIJ : I ≤ J) (T : Subfunctor J.toFunctor)
    (hT : IsClosedSubspace B S hS T)
    (hTsupport : Set.range (pointsMap B S hS T.toFunctor (T.ι ≫ J.ι)) =
      Set.range (pointsMap B S hS J.toFunctor J.ι) \
      Set.range (pointsMap B S hS I.toFunctor I.ι))
    (hTred : HasEtaleLocalProperty B S hS T.toFunctor (fun Y : Scheme.{u} => IsReduced Y))
    (f : V ⟶ J.toFunctor) (hf : IsEtale B S hS f) (hpb : IsIso (pullback.fst T.ι f)) :
    IsElementaryDistinguishedSquare B S hS hJ.1 (Subfunctor.range (Subfunctor.homOfLe hIJ)) f := by
  have hC := isOpenSubspace_of_le B S hS I J hI hIJ
  have hc := (isOpen_range_pointsMap_of_isOpenImmersion B S hS _ hC.2).isClosed_compl
  have hr : Set.range (pointsMap B S hS T.toFunctor T.ι) =
      (Set.range (pointsMap B S hS _ (Subfunctor.range (Subfunctor.homOfLe hIJ)).ι))ᶜ := by
    refine Set.ext fun x ↦ Iff.trans ?_
      (not_congr (mem_range_pointsMap_range_homOfLe_iff B S hS hIJ x)).symm
    have hx : pointsMap B S hS _ J.ι x ∈ Set.range (pointsMap B S hS _ (T.ι ≫ J.ι)) ↔
        x ∈ Set.range (pointsMap B S hS _ T.ι) := by
      rw [pointsMap_comp, Set.range_comp, (pointsMap_injective_of_mono B S hS J.ι).mem_set_image]
    rw [← hx, hTsupport]
    exact and_iff_right ⟨x, rfl⟩
  refine ⟨hV, hC, hf, hc, ?_⟩
  rw [← eq_reducedClosedSubspace B S hS J.toFunctor hJ.1 _ hc T hT hr hTred,
    ← (Subfunctor.isPullback_preimage f T).isoPullback_hom_fst]
  infer_instance

/-! ### The induction principle -/

section Step

variable (X : AlgebraicSpaces B S hS)
  (P : (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) → (Y ⟶ X.1) → Prop)
  (haff : ∀ V : SpacesEtale B S hS X, IsAffineSpace B S hS V.1.left.1 → P V.1.left.1 V.1.hom.hom)
  (hstep : ∀ (W V : SpacesEtale B S hS X) (U : Subfunctor W.1.left.1) (f : V.1.left.1 ⟶ W.1.left.1),
    f ≫ W.1.hom.hom = V.1.hom.hom →
    IsElementaryDistinguishedSquare B S hS W.1.left.property U f →
    IsQuasiCompactSpace B S hS W.1.left.1 → IsAbsolutelyQuasiSeparated B S hS W.1.left.1 →
    IsQuasiCompactSpace B S hS U.toFunctor → IsAffineSpace B S hS V.1.left.1 →
    P U.toFunctor (U.ι ≫ W.1.hom.hom) → P V.1.left.1 V.1.hom.hom →
    P (pullback U.ι f) (pullback.fst U.ι f ≫ U.ι ≫ W.1.hom.hom) → P W.1.left.1 W.1.hom.hom)

include haff hstep in
/-- Let `(U, f : T ⟶ F)` be an elementary distinguished square with a quasi-compact scheme `T`
that is surjective on points.  If `propertyUpToIso` holds for `U`, then it holds for `F`. -/
private theorem propertyUpToIso_of_elementarySquare_scheme {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hFqs : IsAbsolutelyQuasiSeparated B S hS F)
    (g : F ⟶ X.1) (hg : IsEtale B S hS g) (T : BigFppfOver B S hS)
    (hTqc : CompactSpace ((BigFppfOver.toScheme B S hS).obj T)) (U : Subfunctor F)
    (f : yoneda.obj T ⟶ F) (hsq : IsElementaryDistinguishedSquare B S hS hF U f)
    (hsurj : Function.Surjective (pointsMap B S hS (yoneda.obj T) f))
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hQU : propertyUpToIso B S hS X P U.toFunctor (U.ι ≫ g)) :
    propertyUpToIso B S hS X P F g := by
  let R := representableOpenSubobject B S hS T
  obtain ⟨s, hs, hcover⟩ := (isCompact_iff_finite_and_eq_biUnion_affineOpens
    (X := (BigFppfOver.toScheme B S hS).obj T) (U := ⊤)).1 isCompact_univ
  have hfin {t : Set ((BigFppfOver.toScheme B S hS).obj T).affineOpens} (ht : t.Finite) :
      ∃ (D : Subfunctor F) (_ : IsOpenSubspace B S hS D), U ≤ D ∧
      IsQuasiCompactSpace B S hS D.toFunctor ∧ propertyUpToIso B S hS X P D.toFunctor (D.ι ≫ g) ∧
      ∀ A ∈ t, Set.range (pointsMap B S hS _ ((R A).ι ≫ f)) ⊆
        Set.range (pointsMap B S hS D.toFunctor D.ι) := by
    induction t, ht using Set.Finite.induction_on with
    | empty => exact ⟨U, hsq.isOpenSubspace, le_rfl, hUqc, hQU, by simp⟩
    | @insert A t _ _ ih =>
      obtain ⟨C, hC, hUC, hCqc, hQC, hCt⟩ := ih
      obtain ⟨D, hD, hCD, hDqc, hQD, hr⟩ := exists_propertyUpToIso_union_image B S hS X P haff
        hstep
        hF hFqs g hg T U f hsq C hC hUC hCqc hQC A
      refine ⟨D, hD, hUC.trans hCD, hDqc, hQD, Set.forall_mem_insert.2
        ⟨hr ▸ Set.subset_union_right, fun A' hA' ↦
          (hCt A' hA').trans (pointsRange_mono B S hS hCD)⟩⟩
  obtain ⟨D, hD, -, -, hQD, hDs⟩ := hfin hs
  have hDtop : ⊤ ≤ D := le_of_range_pointsMap_ι_subset B S hS hD fun x _ ↦ by
    obtain ⟨y, rfl⟩ := hsurj x
    obtain ⟨A, hA, hy⟩ : ∃ A ∈ s, pointsToScheme B S hS T y ∈ A.1 := by
      simpa using hcover.le (show pointsToScheme B S hS T y ∈ (⊤ : Scheme.Opens _) from trivial)
    obtain ⟨z, rfl⟩ := (mem_range_pointsMap_representableOpenSubobject_iff B S hS T A.1 y).2 hy
    exact hDs A hA ⟨z, pointsMap_comp_apply B S hS _ _ _⟩
  obtain rfl := top_le_iff.1 hDtop
  exact propertyUpToIso_of_iso B S hS X P (asIso (⊤ : Subfunctor F).ι).symm hQD (by simp)

include haff hstep in
/-- The property `propertyUpToIso` holds for the terms of the filtration of
`exists_finiteFiltration_of_isQuasiCompactSpace` ([Stacks, Tag 07ST]), by descending induction. -/
private theorem propertyUpToIso_of_qcqs {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hF : IsAlgebraicSpace B S hS F) (hFqc : IsQuasiCompactSpace B S hS F)
    (hFqs : IsAbsolutelyQuasiSeparated B S hS F) (g : F ⟶ X.1) (hg : IsEtale B S hS g) :
    propertyUpToIso B S hS X P F g := by
  obtain ⟨n, U, -, hU₀, hUn, hU, hle, T, V, f, hT⟩ :=
    exists_finiteFiltration_of_isQuasiCompactSpace B S hS F hF hFqc hFqs
  have hge {p : ℕ} (hp : p ≤ n) : IsEtale B S hS ((U p).ι ≫ g) :=
    isEtale_comp B S hS (isEtale_ι_of_isOpenSubspace (hU p hp)) hg
  have hUnaff : IsAffineSpace B S hS (U n).toFunctor := by
    rw [hUn]
    exact ⟨BigFppfOver.empty B S hS, (inferInstance : IsAffine (∅ : Scheme.{u})),
      nonempty_sheafify_bot_iso_initialObj B S hS F hF⟩
  have key {p : ℕ} (hp : p ≤ n) : IsQuasiCompactSpace B S hS (U p).toFunctor ∧
      propertyUpToIso B S hS X P (U p).toFunctor ((U p).ι ≫ g) := by
    induction hp using Nat.decreasingInduction with
    | self => exact ⟨hUnaff.isQuasiCompactSpace,
        propertyUpToIso_of_isAffineSpace B S hS X P haff hUnaff _ (hge le_rfl)⟩
    | of_succ p hp ih =>
      obtain ⟨hTc, hTs, hTr, hVqc, -, hsurj, hf, hpb⟩ := hT ⟨p, hp⟩
      have hUp := hU p hp.le
      let t := asIso (Subfunctor.toRange (Subfunctor.homOfLe (hle p hp)))
      refine ⟨⟨V ⟨p, hp⟩, f ⟨p, hp⟩, hVqc, hsurj, hf⟩,
        propertyUpToIso_of_elementarySquare_scheme B S hS X P haff hstep hUp.1
          (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hUp.1 hFqs
            (isQuasiSeparated_of_mono B S hS (U p).ι inferInstance)) _ (hge hp.le)
          (V ⟨p, hp⟩) hVqc _
          (f ⟨p, hp⟩) (isElementaryDistinguishedSquare_of_reducedStratum B S hS
            (isAlgebraicSpace_yoneda B S hS _) _ _ (hU _ hp) hUp (hle p hp) _ hTc hTs hTr _ hf hpb)
          ((presheafSurjective_iff_isSurjective_yoneda B S hS _ hUp.1 _ _).1 hsurj)
          (ih.1.of_iso B S hS t) (propertyUpToIso_of_iso B S hS X P t.symm ih.2 ?_)⟩
      exact (reassoc_of% Subfunctor.inv_toRange_homOfLe_ι (hle p hp)) _
  have h := (key n.zero_le).2
  rw [hU₀] at h
  exact propertyUpToIso_of_iso B S hS X P (asIso (⊤ : Subfunctor F).ι).symm h (by simp)

end Step

/-- **Stacks 08GP**.  Let `P` be a property of the algebraic spaces étale over `X` that holds for
the affine ones and passes along elementary distinguished squares with affine étale member.  Then
`P` holds for all quasi-compact and quasi-separated ones. -/
@[stacks 08GP "every quasi-compact quasi-separated étale object"]
public theorem qcqs_induction_on
    (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (P : (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) →
      (Y ⟶ X.1) → Prop)
    (haff : ∀ V : SpacesEtale B S hS X,
      IsAffineSpace B S hS V.1.left.1 →
        P V.1.left.1 V.1.hom.hom)
    (hstep : ∀ (W V : SpacesEtale B S hS X)
      (U : Subfunctor W.1.left.1)
      (f : V.1.left.1 ⟶ W.1.left.1),
      (f ≫ W.1.hom.hom = V.1.hom.hom) →
      IsElementaryDistinguishedSquare B S hS W.1.left.property U f →
      IsQuasiCompactSpace B S hS W.1.left.1 →
      IsAbsolutelyQuasiSeparated B S hS W.1.left.1 →
      IsQuasiCompactSpace B S hS U.toFunctor →
      IsAffineSpace B S hS V.1.left.1 →
      P U.toFunctor (U.ι ≫ W.1.hom.hom) →
      P V.1.left.1 V.1.hom.hom →
      P (pullback U.ι f)
        (pullback.fst U.ι f ≫ U.ι ≫ W.1.hom.hom) →
      P W.1.left.1 W.1.hom.hom) :
    ∀ Y : SpacesEtale B S hS X,
      IsQuasiCompactSpace B S hS Y.1.left.1 →
      IsAbsolutelyQuasiSeparated B S hS Y.1.left.1 →
      P Y.1.left.1 Y.1.hom.hom :=
  fun Y hYqc hYqs ↦ by
    simpa using propertyUpToIso_of_qcqs B S hS X P haff hstep Y.1.left.property hYqc hYqs
      Y.1.hom.hom Y.2 _ (Iso.refl _)

/-- **Stacks 08GP** for the space `X` itself.  Let `X` be a quasi-compact and quasi-separated
algebraic space and `P` a property of the algebraic spaces étale over `X` that holds for the
affine ones and passes along elementary distinguished squares with affine étale member.  Then `P`
holds for `X`. -/
@[stacks 08GP "the base space"]
public theorem qcqs_induction_on_self
    (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
    (P : (Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) →
      (Y ⟶ X.1) → Prop)
    (haff : ∀ V : SpacesEtale B S hS X,
      IsAffineSpace B S hS V.1.left.1 →
        P V.1.left.1 V.1.hom.hom)
    (hstep : ∀ (W V : SpacesEtale B S hS X)
      (U : Subfunctor W.1.left.1)
      (f : V.1.left.1 ⟶ W.1.left.1),
      (f ≫ W.1.hom.hom = V.1.hom.hom) →
      IsElementaryDistinguishedSquare B S hS W.1.left.property U f →
      IsQuasiCompactSpace B S hS W.1.left.1 →
      IsAbsolutelyQuasiSeparated B S hS W.1.left.1 →
      IsQuasiCompactSpace B S hS U.toFunctor →
      IsAffineSpace B S hS V.1.left.1 →
      P U.toFunctor (U.ι ≫ W.1.hom.hom) →
      P V.1.left.1 V.1.hom.hom →
      P (pullback U.ι f)
        (pullback.fst U.ι f ≫ U.ι ≫ W.1.hom.hom) →
      P W.1.left.1 W.1.hom.hom) :
    P X.1 (𝟙 X.1) :=
  qcqs_induction_on B S hS X P haff hstep
    ⟨Over.mk (𝟙 X), isEtale_of_iso B S hS (Iso.refl X.1)⟩ hXqc hXqs

end AlgebraicGeometry.Space

end
