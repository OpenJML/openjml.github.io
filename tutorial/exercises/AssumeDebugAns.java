// openjml --esc AssumeDebugAns.java
public class AssumeDebugAns {
    private /*@ spec_public @*/ int a;
    private /*@ spec_public @*/ int b;

    /** swap without using a temporary variable **/
    public void swap(int x, int y) {
        // add an assume statement (or several) below
        //@ assume Integer.MIN_VALUE <= x+y <= Integer.MAX_VALUE;

        a = x;
        b = y;
        //@ assert a == x && b == y;

        a = a + b;
        b = a - b;
        a = a - b;

        //@ assert a == y && b == x;
    }
}
