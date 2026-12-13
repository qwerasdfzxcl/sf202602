From Stdlib Require Import String List Bool.
From ITreeS Require Import ITreeDefinition Interp.

Import ListNotations ITree ITreeNotations.
Local Open Scope string_scope.
Local Open Scope itree_scope.

(** 메모 기록기. 한 줄씩 읽고, 비어 있지 않은 줄을 1번부터 번호를 붙여
    저장합니다. 정확히 "done"을 읽으면 저장한 줄 수를 반환하고 종료합니다. *)
Variant noteE : Type -> Type :=
| ReadNote : noteE string
| SaveNote (number : nat) (line : string) : noteE unit.

Variant consoleE : Type -> Type :=
| ReadLine : consoleE string
| PrintEntry (number : nat) (line : string) : consoleE unit
| PrintSaved : consoleE unit.

(** 1. [collect_step count]를 구현하세요. [count]는 지금까지 저장한 줄 수입니다.
    [ReadNote]로 한 줄을 읽은 다음 "done"이면 [count]를 반환하며 반복을
    끝내고, 빈 줄이면 [count]를 유지하며 계속합니다. 그 밖의 줄은
    [SaveNote]로 [S count]번에 저장하고, 저장한 줄 수를 늘린 뒤 계속합니다. *)
Definition collect_step (count : nat) : itree noteE (nat + nat) :=
    s <- trigger ReadNote;;
    match (String.eqb s "done") with
    | true => Ret (inr count)
    | false => 
        match (String.eqb s "") with
        | true => Ret (inl count)
        | false =>  
            trigger (SaveNote (S count) s);; 
            Ret (inl (S count))
        end
    end.

(** 2. [ITree.iter]로 [collect]를 구현하세요. 초기 저장 개수는 0입니다. *)
Definition collect : itree noteE nat :=
    iter collect_step 0.

(** 3. [to_console]은 [ReadNote]를 [ReadLine]으로, [SaveNote]를 같은 번호와
    내용의 [PrintEntry]로 바꿉니다. [translate]로 이를 [collect]에 적용하세요. *)
Definition to_console (X : Type) (event : noteE X) : consoleE X :=
    match event with
    | ReadNote => ReadLine
    | SaveNote n s => PrintEntry n s
    end.

Definition console_collect : itree consoleE nat :=
    translate to_console collect.

(** 4. [add_confirmation]은 [PrintEntry]를 실행한 직후 [PrintSaved]도
    한 번 실행합니다. 나머지 이벤트는 그대로 한 번 실행하세요.
    [interp]로 이 핸들러를 [console_collect]에 적용하세요. *)
Definition add_confirmation (X : Type) (event : consoleE X) : itree consoleE X :=
    match event with
    | ReadLine => trigger ReadLine
    | PrintEntry n s => 
        trigger (PrintEntry n s);; 
        trigger (PrintSaved)
    | PrintSaved => trigger PrintSaved
    end.

Definition program : itree consoleE nat :=
    interp add_confirmation console_collect.

(** 5. 저장된 메모 목록을 다시 출력하는 [replay]를 [lines]에 대한
    [Fixpoint]로 작성하세요. [start]는 첫 줄에 붙일 번호입니다.
    목록의 모든 줄에 차례대로 번호를 붙이고, 각 줄마다 [PrintEntry]와
    [PrintSaved]를 이 순서로 실행합니다. 마지막에는 출력한 줄 수를 반환합니다.
    예: [replay 5 ["a"; "b"]]는 5번 "a", 6번 "b"를 출력한 뒤 2를 반환합니다. *)

Fixpoint replay (start : nat) (lines : list string) : itree consoleE nat :=
    match lines with
    | [] => Ret 0
    | h :: t =>
        trigger (PrintEntry start h);;
        trigger (PrintSaved);;
        x <- replay (S start) t;;
        Ret (S x)
    end.

(** 아래부터는 제공된 테스트 코드입니다. 각 테스트는 입력을 주는 위치와
    출력 순서를 검사한 뒤, 마지막에 반환되는 저장 개수까지 확인합니다. *)
Inductive trace_step : Type :=
| InputLine (line : string)
| PrintedEntry (number : nat) (line : string)
| PrintedSaved.

Fixpoint check_trace (fuel : nat) (expected : list trace_step) (result : nat)
    (tree : itree consoleE nat) : bool :=
  match fuel with
  | O => false
  | S remaining =>
      match expected, tree with
      | _, Tau next => check_trace remaining expected result next
      | [], Ret count => Nat.eqb count result
      | step :: rest, Vis event k =>
          match event in consoleE X return (X -> itree consoleE nat) -> bool with
          | ReadLine => fun k =>
              match step with
              | InputLine line => check_trace remaining rest result (k line)
              | _ => false
              end
          | PrintEntry number line => fun k =>
              match step with
              | PrintedEntry expected_number expected_line =>
                  Nat.eqb number expected_number && String.eqb line expected_line &&
                  check_trace remaining rest result (k tt)
              | _ => false
              end
          | PrintSaved => fun k =>
              match step with
              | PrintedSaved => check_trace remaining rest result (k tt)
              | _ => false
              end
          end k
      | _, _ => false
      end
  end.

Definition practice_tests : list (string * bool) :=
  [("quit immediately",
      check_trace 100 [InputLine "done"] 0 program);
   ("number two entries and confirm each one",
      check_trace 100
        [InputLine "alpha"; PrintedEntry 1 "alpha"; PrintedSaved;
         InputLine "beta"; PrintedEntry 2 "beta"; PrintedSaved; InputLine "done"]
        2 program);
   ("skip empty lines without changing the count",
      check_trace 100
        [InputLine ""; InputLine "alpha"; PrintedEntry 1 "alpha"; PrintedSaved;
         InputLine ""; InputLine "done"]
        1 program);
   ("stop word is case sensitive",
      check_trace 100
        [InputLine "Done"; PrintedEntry 1 "Done"; PrintedSaved; InputLine "done"]
        1 program);
   ("replay an empty list",
      check_trace 100 [] 0 (replay 5 []));
   ("replay two entries from a chosen number",
      check_trace 100
        [PrintedEntry 5 "a"; PrintedSaved; PrintedEntry 6 "b"; PrintedSaved]
        2 (replay 5 ["a"; "b"]));
   ("replay every line in the saved list",
      check_trace 100
        [PrintedEntry 9 "done"; PrintedSaved; PrintedEntry 10 ""; PrintedSaved]
        2 (replay 9 ["done"; ""]))].

Compute practice_tests.
(* [Compute practice_tests.]의 결과가 모두 [true]인지 확인하세요. *)
