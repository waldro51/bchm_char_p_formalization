module
public import BCHM.Session1.ResidueRank

/-! Counting a tower of residue groups. In the application each
transition is reduction of coefficients at finitely many geometric
points. Only the first layer needs a finiteness theorem. -/

@[expose] public noncomputable section
open scoped Classical
namespace BCHM.Session1.Lattice
variable {ℓ r : ℕ}

theorem kernel_bound {G H E : Type*} [AddCommGroup G] [AddCommGroup H]
    (ρ : G →+ H) (i : E → G) (h : ∀ z, ρ z = 0 → ∃ e, i e = z) :
    Nonempty (G ↪ H × E) := by
  let p := Function.invFun ρ
  have hh (x : G) : ρ (x - p (ρ x)) = 0 := by
    rw [map_sub,sub_eq_zero]
    exact (Function.invFun_eq (f := (ρ : G → H)) ⟨x,rfl⟩).symm
  choose digit hd using fun x => h _ (hh x)
  refine ⟨⟨fun x => (ρ x,digit x),fun x y he => ?_⟩⟩
  have hx : ρ x = ρ y := congrArg Prod.fst he
  have hy : digit x = digit y := congrArg Prod.snd he
  have hc := hd x
  rw [hy,hd,hx] at hc
  exact (sub_left_inj.mp hc).symm

variable (A : ℕ → Type*) [∀ n, AddCommGroup (A n)]

def ControlledKernels : Prop :=
  ∀ n : ℕ, 0 < n → ∃ (ρ : A (n+1) →+ A n) (i : A 1 → A (n+1)),
    ∀ z, ρ z = 0 → ∃ e, i e = z

theorem power_bound (h : ControlledKernels A) (hℓ : 1 < ℓ) [Finite (A 1)] :
    ∃ r : ℕ, ∀ n : ℕ, 0 < n → Nonempty (A n ↪ Fin (ℓ ^ (n*r))) := by
  let _ := Fintype.ofFinite (A 1)
  let r := Fintype.card (A 1)
  obtain ⟨f⟩ : Nonempty (A 1 ↪ Fin (ℓ ^ (1*r))) :=
    Function.Embedding.nonempty_of_card_le (by
      rw [Fintype.card_fin,one_mul]
      exact (Nat.lt_pow_self hℓ).le)
  refine ⟨r,fun n hn => ?_⟩
  induction n,hn using Nat.le_induction with
  | base => exact ⟨f⟩
  | succ n hn ih =>
    obtain ⟨ρ,i,hi⟩ := h n hn
    obtain ⟨a⟩ := kernel_bound ρ i hi
    obtain ⟨b⟩ := ih
    obtain ⟨c⟩ : Nonempty ((Fin (ℓ ^ (n*r)) × Fin (ℓ ^ (1*r))) ↪ Fin (ℓ ^ ((n+1)*r))) :=
      Function.Embedding.nonempty_of_card_le (by
        rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin,
          Nat.add_mul,pow_add])
    exact ⟨(a.trans (b.prodMap f)).trans c⟩

theorem controlled_product {I : Type*} (B : I → ℕ → Type*) [∀ i n, AddCommGroup (B i n)]
    (h : ∀ t, ControlledKernels (B t)) :
    ControlledKernels (fun n => ∀ t, B t n) := by
  intro n hn
  choose ρ i hi using fun t => h t n hn
  refine ⟨{ toFun := fun x t => ρ t (x t)
            map_zero' := funext fun t => map_zero _
            map_add' := fun x y => funext fun t => map_add _ _ _ },
    fun e t => i t (e t), fun z hz => ?_⟩
  choose y hy using fun t => hi t (z t) (congrFun hz t)
  exact ⟨y,funext hy⟩

end BCHM.Session1.Lattice
end
