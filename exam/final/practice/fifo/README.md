# 두 칸 FIFO

FIFO 핸들은 연속된 메모리 세 칸의 시작 주소다. 오프셋 `0`은 길이, `1`은 첫 원소, `2`는 두 번째 원소다. `Queue R l xs`는 핸들 `l`의 세 칸을 모두 소유한다. 사용 중인 칸의 값은 리스트 `xs`와 일치하고, 비어 있는 칸에는 임의의 정수가 들어갈 수 있다.

| 연산 | 입력 큐 `xs` | 결과 큐 | 반환값 |
| --- | --- | --- | --- |
| `new ()` | 새 큐 | `[]` | 핸들 `l` |
| `enqueue (l, x)` | 길이가 `0` 또는 `1` | `xs ++ [x]` | `true` |
| `enqueue (l, x)` | 길이가 `2` | `xs` | `false` |
| `dequeue l` | `[]` | `[]` | `None` |
| `dequeue l` | `x :: rest` | `rest` | `Some x` |

1. `FifoRes.v`에서 `queue_own`을 정의하고, 세 칸의 소유권과 `fifo_contents`를 꺼내고 다시 묶는 법칙을 증명한다.
2. `FifoA.v`에서 직접 리소스 이벤트로 연산을 명세한다. `new`는 핸들을 선택한 뒤 빈 큐의 소유권을 넘긴다. `enqueue`와 `dequeue`는 `Take`로 큐의 리스트를 받고, `Assume`으로 그 큐를 받아 위 표의 결과 큐를 `Guarantee`로 돌려준다.
3. `FifoIA.v`에서 `FifoI.t ★ MemA.t ∅`를 `FifoA.t R`로 refinement한다. `mAllocT`, `mLoad`, `mStore`를 쓰면서 빈 큐, 원소 하나, 가득 찬 큐의 경우에 세 칸이 어떻게 바뀌는지 추적한다. [CRIS 메모리 전술](../../CRIS_tactics.md#target-memory-calls)
4. `ClientIA.v`에서 `ClientI.t ★ FifoA.t R`가 `ClientA.t`를 refinement함을 증명한다. 클라이언트는 큐 하나를 만들고 `n`라운드 동안 재사용한다. 매 라운드마다 정수 두 개를 읽어 넣고, 꺼낸 값을 입력 순서로 출력한다. `n`에 대한 귀납가설을 적용할 때 큐가 다시 비어 있어야 한다.

`FifoI.v`, `ClientI.v`, `ClientA.v`, 헤더와 공개 리소스 타입은 제공한다. `FifoIA.v`와 `ClientIA.v`의 일반 정리에서는 `R`의 법칙을 쓰고, 제공된 `ctxr_fifo`에서 `fifo_instance`를 적용한다.

Rocq와 CRIS 의존성을 설정한 뒤 저장소 루트에서 빌드한다.

```sh
make -C CRIS-examples sequential/imp_system/mem/MemTactics.vo
make -C exam/final/practice/fifo
```
