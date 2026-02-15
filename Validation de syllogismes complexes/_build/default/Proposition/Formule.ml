(** Le module Formule contient les types et définitions de base permettant la
    manipulation des formules de la logique propositionnelle. *)

(** Type des formules de la logique propositionnelle, avec des string comme
    atomes. *)
type formule =
  | Bot
  | Top
  | Atome of string
  | Imp of (formule * formule)
  | Ou of (formule * formule)
  | Et of (formule * formule)
  | Non of formule

(* ----------------- Exercice 1 : Hauteur ----------------- *)

(** Calcule la hauteur de l'arbre syntaxique d'une formule. *)
let rec hauteur (f : formule) : int = match f with
  |Bot | Top | Atome(_) -> 1
  |Non f1 -> 1 + hauteur(f1)
  | Et (f1, f2)
  | Ou (f1, f2)
  | Imp (f1, f2) -> 1 + max (hauteur f1) (hauteur f2);;


(* ----------------- Exercice 2 : Représentation en chaîne de caractères ----------------- *)

(** Conversion d'une formule en chaîne de caractères. *)
let rec string_of_formule : formule -> string = function
  | Bot -> "⊥"
  | Top -> "⊤"
  | Atome s -> s
  | Et (f, g) ->
      String.concat ""
        [ "("; string_of_formule f; "∧"; string_of_formule g; ")" ]
  | Ou (f, g) ->
     String.concat ""
       ["(";  string_of_formule f ; " ∨ " ; string_of_formule g ; ")"]
  | Imp (f, g) ->
     String.concat ""
       ["(";  string_of_formule f ; " → " ; string_of_formule g ; ")"]
  | Non f ->
     String.concat ""
       ["¬" ; string_of_formule f];;

  

(* ----------------- Exercice 3 : Conversion depuis une liste ----------------- *)

(** Combine deux formules par conjonction avec simplification. *)
let combine_conj (f1 : formule) (f2 : formule) : formule = match f1, f2 with
   | Bot, _ | _, Bot -> Bot
   | Top, f -> f
   | f, Top -> f
   | _ -> Et(f1, f2);;

(** Transforme une liste de formules [[f1; f2; ... ; fl]] en la formule
    [f1 ∧ f2 ∧ ... ∧ fl] en considérant les éléments suivants : Si un des [fi]
    vaut [Bot], renvoie [Bot]. Si un des [fi] vaut [Top], il n'apparait pas dans
    le résultat. Si tous les [fi] valent [Top], renvoie [Top]. *)
let conj_of_list (lf : formule list) : formule = List.fold_left combine_conj Top lf



(** Combine deux formules par disjonction avec simplification. *)
let combine_disj (f1 : formule) (f2 : formule) : formule =  match f1, f2 with
  | Top, _ | _, Top -> Top
  | Bot, f -> f
  | f, Bot -> f
  | _ -> Ou(f1, f2);;


(** Transforme une liste de formules [[f1; f2; ... ; fl]] en la formule
    [f1 ∨ f2 ∨ ... ∨ fl] en considérant les éléments suivants : Si un des [fi]
    vaut [Top], renvoie [Top]. Si un des [fi] vaut [Bot], il n'apparait pas dans
    le résultat. Si tous les [fi] valent [Bot], renvoie [Bot]. *)
let disj_of_list (lf : formule list) : formule = List.fold_left combine_disj Bot lf;;




(* --- Exercice 4 : Fonctions d'évaluation ------- *)

type interpretation = string -> bool
(** Type des interprétations. *)

(** Évalue une formule en fonction d'une interprétation. *)
let rec eval (i : interpretation) (f : formule) : bool = match f with
  | Bot -> false
  | Top -> true
  | Atome s -> i s
  | Imp (f, g) -> not (eval i f) || eval i g
  | Ou (f, g) -> eval i f || eval i g
  | Et (f, g) -> eval i f && eval i g
  | Non f -> not (eval i f);;



(* --- Exercice 5 : Tests de satisfaisabilité ------- *)



(** Transforme une liste de string en une interprétation. *)
let interpretation_of_list (ls : string list) : interpretation = fun s -> List.mem s ls;;
  

(** Calcule la liste de toutes les sous-listes d'une liste donnée. *)
let rec all_sublists (l : 'a list) : 'a list list = match l with
  | [] -> [[]]
  | hd :: tl -> let sublists_of_tl = all_sublists tl in
                   let new_sublists = List.map (fun sub -> hd :: sub) sublists_of_tl in
                      sublists_of_tl @ new_sublists;;

(** Calcule toutes les interprétations pour une liste d'atomes donnée. *)
let all_interpretations (ls : string list) : interpretation list =
   let all_lists = all_sublists ls in
      List.map interpretation_of_list all_lists;;


(** Fonction récursive auxiliaire pour collecter tous les atomes avec doublons.
    Note : Les constructeurs Bot et Top ne contiennent pas d'atomes. *)
let rec atomes_doublons (f : formule) : string list = match f with
  | Bot | Top -> []
  | Atome s -> [s]
  | Non f' -> atomes_doublons f'
  | Imp (f1, f2) | Ou (f1, f2) | Et (f1, f2) ->
     (atomes_doublons f1) @ (atomes_doublons f2);;


(** Calcule la liste (triée et sans doublon) des atomes d'une formule.*)
let atomes (f : formule) : string list =
   let atomes_doublons = atomes_doublons f in
       List.sort_uniq String.compare atomes_doublons;;



(** Détermine si une formule est satisfaisable. *)
let est_satisfaisable (f : formule) : bool =
    let atomes_l = atomes f in
       let all_interps = all_interpretations atomes_l in
           List.exists (fun i -> eval i f) all_interps;;


(** Renvoie un témoin de la satisfaisabilité d'une formule, s'il en existe. *)
let ex_sat (f : formule) : interpretation option = 
    let atomes_l = atomes f in
       let all_interps = all_interpretations atomes_l in
           try
               let interp_satisfaisant = List.find (fun i -> eval i f) all_interps in
                  Some interp_satisfaisant
           with Not_found -> None;;

(** Détermine si une formule est une tautologie. *)
let est_tautologie (f : formule) : bool =
    let atomes_l = atomes f in
       let all_interps = all_interpretations atomes_l in
           List.for_all (fun i -> eval i f) all_interps;;

(** Détermine si une formule est une contradiction. *)
let est_contradiction (f : formule) : bool =
   let atomes_l = atomes f in
      let all_interps = all_interpretations atomes_l in
          List.for_all (fun i -> not (eval i f)) all_interps;;

(** Détermine si une formule est contingente. *)
let est_contingente (f : formule) : bool =
   let satisfiable = est_satisfaisable f in
      let non_tautologie = not (est_tautologie f) in
         satisfiable && non_tautologie;;

(* ----------------- Exercice 8 : Tables de vérité ----------------- *)

type ligne = string list * bool
(** Type d'une ligne d'une table de vérité. *)

type table = ligne list
(** Type d'une table de vérité. *)

(** Calcule la table de vérité associée à une formule. *)
let table_of_formule (f : formule) : table =
   let atomes_l = atomes f in
      let all_sublists_of_atomes = all_sublists atomes_l in
         List.map (fun sublist -> 
                 let i = interpretation_of_list sublist in
                    let result = eval i f in
                    (sublist, result)) all_sublists_of_atomes;;


(** Calcule l'union triée et sans doublons de deux listes de chaînes. *)
let union_atomes (l1 : string list) (l2 : string list) : string list = List.sort_uniq String.compare (l1 @ l2);;

(** Construit la table de vérité de f sur l'alphabet alpha U atomes(f). *)
let table_verite_with (alpha : string list) (f : formule) : table =
   let atomes_formule = atomes f in
      let total_alphabet = union_atomes alpha atomes_formule in
         let all_sublists_of_alphabet = all_sublists total_alphabet in
            let table_non_ordonnee = 
               List.map (fun sublist ->
                       let i = interpretation_of_list sublist in
                          let result = eval i f in
                             (sublist, result)) all_sublists_of_alphabet in
                                List.rev table_non_ordonnee;;

