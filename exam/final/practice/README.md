# 기말고사 연습문제

- [Echo](echo/Echo.v)에서 `ITree.iter`로 입력을 반복해서 처리한다.
- [메모 기록기](itree_practice/ITreePractice.v)에서 `iter`, `translate`, `interp`, `Fixpoint`를 연습한다.
- [Clock](clock/README.md)에서 시계의 리소스와 단조 증가를 증명한다.
- [누적 계량기](meter/README.md)에서 스냅샷을 연결해 임의의 증가량 `delta`에 대해 `old + delta <= new`를 증명한다.
- [키별 레지스터](registers/README.md)에서 `ghost_map`으로 빈 맵을 할당하고, 삽입·조회·갱신과 키별 소유권을 연습한다.
- [두 칸 FIFO](fifo/README.md)에서 메모리 세 칸의 소유권을 추적하고, 같은 큐를 재사용하는 클라이언트를 귀납으로 증명한다.
- [연결 리스트 스택](stack/README.md)에서 리스트 리소스와 스택 연산을 증명한다.

저장소의 [README](../../../README.md)에 따라 Rocq와 CRIS 의존성을 설정한다.
각 문제 디렉터리의 `_CoqProject`를 사용하고, 그 디렉터리에서 `make`로 빌드한다.
시계, 계량기, 레지스터에서 사용하는 공용 리소스는 [lib](lib/README.md)에 있다.
