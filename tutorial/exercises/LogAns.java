// openjml --esc LogAns.java
public class LogAns {
    private /*@ spec_public @*/ String text = "";

    //@ public constraint \old(text.length()) <= text.length();

    //@ assignable text;
    //@ ensures text.equals(\old(text + s));
    public void add(String s) {
        text += s;
        //@ assume text.equals(\old(text + s));  // temporary
    }

    public void test() {
        LogAns l = new LogAns();
        l.add("something");        
        int oldlen = l.text.length();
        l.add("something else");
        //@ assert oldlen <= l.text.length();
    }

}
